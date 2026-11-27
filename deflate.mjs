// deflate.mjs — an original optimal-parsing DEFLATE encoder.
//
// Written from the DEFLATE format (RFC 1951) and standard compression
// ideas: hash-chain match finding, a cost-aware lazy first pass for
// symbol statistics, a shortest-path (dynamic programming) parse that
// picks literals and matches by their Huffman bit cost, length-limited
// Huffman codes, greedy block splitting, and a dynamic-Huffman block
// writer. It emits one zlib stream (header + raw deflate + Adler-32).
// No code is copied from any existing compressor.
//
// The caller verifies the stream by inflating it and comparing sizes
// with zlib; on any internal inconsistency this returns null and the
// caller falls back to zlib.

/* ---------- DEFLATE tables ---------- */
const LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXTRA = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];

function lenSymOf(len) {
  let lo = 0, hi = LEN_BASE.length - 1;
  while (lo < hi) { const mid = (lo + hi + 1) >> 1; if (LEN_BASE[mid] <= len) lo = mid; else hi = mid - 1; }
  return 257 + lo;
}
function distSymOf(d) {
  let lo = 0, hi = DIST_BASE.length - 1;
  while (lo < hi) { const mid = (lo + hi + 1) >> 1; if (DIST_BASE[mid] <= d) lo = mid; else hi = mid - 1; }
  return lo;
}
/** Candidate match lengths for a match of length L: 3, and the longest
 *  length of each length code whose range reaches into [3, L]. Within one
 *  length code every length costs the same bits, so the longest dominates. */
function candidateLengths(L, out) {
  let n = 0;
  out[n++] = 3;
  for (let c = 0; c < LEN_BASE.length; c++) {
    const base = LEN_BASE[c];
    if (base > L) break;
    const top = Math.min(L, base + (1 << LEN_EXTRA[c]) - 1);
    if (top !== 3) out[n++] = top;
  }
  if (L !== 3 && out[n - 1] !== L) out[n++] = L;
  return n;
}

/* ---------- Scratch buffers ----------
 * The big typed arrays are reused across calls (the entry compresses one
 * image at a time, and deflateOptimal consumes its match arrays before
 * the next call). Re-allocating them per image lets freed ArrayBuffers
 * pile up in RSS; reusing them keeps the peak near the live set. The
 * match arrays returned by findMatches are scratch: consume them before
 * the next findMatches call. */
let SCRATCH = null;
function getScratch(n) {
  if (SCRATCH === null || SCRATCH.n < n) {
    SCRATCH = {
      n,
      head: new Int32Array(HASH_SIZE).fill(-1),
      head4: new Int32Array(HASH_SIZE).fill(-1),
      head3: new Int32Array(HASH3_SIZE).fill(-1),
      prev: new Int32Array(n).fill(-1),
      prev4: new Int32Array(n).fill(-1),
      lenA: new Uint16Array(n),
      distA: new Uint16Array(n),
      lenB: new Uint16Array(n),
      distB: new Uint16Array(n),
      cost: new Int32Array(n + 1),
      choiceLen: new Uint16Array(n + 1),
      choiceDist: new Uint16Array(n + 1),
    };
  }
  return SCRATCH;
}

/* ---------- Adler-32 ---------- */
function adler32(data) {
  let a = 1, b = 0;
  for (let i = 0; i < data.length;) {
    const end = Math.min(data.length, i + 5552);
    for (; i < end; i++) { a += data[i]; b += a; }
    a %= 65521; b %= 65521;
  }
  return ((b << 16) | a) >>> 0;
}

/* ---------- Length-limited Huffman codes ----------
 * Heap Huffman for the optimal (uncapped) lengths, then a length repair
 * when a length exceeds maxBits: count lengths capped at maxBits (so the
 * capped Kraft sum is 1 plus the overflow excess), and repeatedly split
 * one leaf just below maxBits into two (Kraft-neutral) while dropping one
 * capped overflow leaf (Kraft down by 2^-maxBits). The number of steps is
 * exactly the excess in units of 2^-maxBits: each overflow leaf at true
 * length L contributes (1 - 2^(maxBits-L)), and the sum over the leaves of
 * one depth-maxBits subtree is 1, so the total is an integer. Lengths are
 * then reassigned by frequency, least frequent first getting the longest. */
function huffmanLengths(freq, maxBits) {
  const n = freq.length;
  const len = new Uint8Array(n);
  const syms = [];
  for (let i = 0; i < n; i++) if (freq[i] > 0) syms.push(i);
  if (syms.length === 0) return len;
  if (syms.length === 1) { len[syms[0]] = 1; return len; }
  // Min-heap Huffman tree over parallel arrays.
  const w = [], left = [], right = [], sym = [];
  const heap = [];
  const less = (a, b) => w[a] < w[b] || (w[a] === w[b] && a < b);
  const push = (x) => {
    heap.push(x);
    let i = heap.length - 1;
    while (i > 0) { const p = (i - 1) >> 1; if (less(heap[i], heap[p])) { const t = heap[i]; heap[i] = heap[p]; heap[p] = t; i = p; } else break; }
  };
  const pop = () => {
    const top = heap[0];
    const last = heap.pop();
    if (heap.length > 0) {
      heap[0] = last;
      let i = 0;
      for (;;) {
        const l = 2 * i + 1, r = l + 1;
        let m = i;
        if (l < heap.length && less(heap[l], heap[m])) m = l;
        if (r < heap.length && less(heap[r], heap[m])) m = r;
        if (m === i) break;
        const t = heap[i]; heap[i] = heap[m]; heap[m] = t; i = m;
      }
    }
    return top;
  };
  for (const s of syms) { w.push(freq[s]); left.push(-1); right.push(-1); sym.push(s); push(w.length - 1); }
  while (heap.length > 1) {
    const a = pop(), b = pop();
    w.push(w[a] + w[b]); left.push(a); right.push(b); sym.push(-1);
    push(w.length - 1);
  }
  const root = heap[0];
  const depth = new Int32Array(w.length).fill(-1);
  const stack = [root];
  depth[root] = 0;
  while (stack.length > 0) {
    const x = stack.pop();
    if (sym[x] >= 0) { len[sym[x]] = depth[x]; continue; }
    depth[left[x]] = depth[x] + 1;
    depth[right[x]] = depth[x] + 1;
    stack.push(left[x], right[x]);
  }
  let maxLen = 0;
  for (const s of syms) if (len[s] > maxLen) maxLen = len[s];
  if (maxLen <= maxBits) {
    let kraft = 0;
    for (const s of syms) kraft += 1 / (1 << len[s]);
    if (Math.abs(kraft - 1) > 1e-9) return null;
    return len;
  }
  // Length repair.
  const blCount = new Int32Array(maxBits + 2);
  for (const s of syms) blCount[Math.min(len[s], maxBits)]++;
  let steps = 0;
  for (const s of syms) if (len[s] > maxBits) steps += 1 - Math.pow(2, maxBits - len[s]);
  steps = Math.round(steps);
  for (let it = 0; it < steps; it++) {
    let m = maxBits - 1;
    while (m > 0 && blCount[m] === 0) m--;
    if (m === 0) return null;
    blCount[m]--; blCount[m + 1] += 2; blCount[maxBits]--;
  }
  // Reassign: least frequent symbols get the longest codes.
  const order = [...syms].sort((a, b) => (freq[a] - freq[b]) || (a - b));
  let idx = 0;
  for (let bits = maxBits; bits >= 1; bits--) {
    for (let k = 0; k < blCount[bits]; k++) {
      if (idx >= order.length) return null;
      len[order[idx++]] = bits;
    }
  }
  if (idx !== order.length) return null;
  let kraft = 0;
  for (const s of syms) {
    if (len[s] < 1 || len[s] > maxBits) return null;
    kraft += 1 / (1 << len[s]);
  }
  if (Math.abs(kraft - 1) > 1e-9) return null;
  return len;
}

/** Canonical codes from lengths: codes[s] is the code value, lengths as given. */
function canonicalCodes(lengths) {
  const maxLen = Math.max(0, ...lengths);
  const count = new Int32Array(maxLen + 1);
  for (const l of lengths) if (l > 0) count[l]++;
  const next = new Int32Array(maxLen + 1);
  let code = 0;
  for (let b = 1; b <= maxLen; b++) { code = (code + count[b - 1]) << 1; next[b] = code; }
  const codes = new Uint16Array(lengths.length);
  for (let s = 0; s < lengths.length; s++) {
    const l = lengths[s];
    if (l > 0) codes[s] = next[l]++;
  }
  return { codes, maxLen };
}

function reverseBits(code, len) {
  let r = 0;
  for (let i = 0; i < len; i++) { r = (r << 1) | (code & 1); code >>= 1; }
  return r;
}

/* ---------- Bit writer (DEFLATE: bits LSB-first into bytes; Huffman codes MSB-first) ---------- */
class BitWriter {
  constructor() { this.bytes = []; this.acc = 0; this.nbits = 0; }
  write(value, count) {
    this.acc |= (value & ((count === 32 ? 0xffffffff : (1 << count) - 1))) << this.nbits;
    this.nbits += count;
    while (this.nbits >= 8) { this.bytes.push(this.acc & 0xff); this.acc >>>= 8; this.nbits -= 8; }
  }
  writeCode(code, len) { this.write(reverseBits(code, len), len); }
  finish() {
    if (this.nbits > 0) this.bytes.push(this.acc & 0xff);
    return new Uint8Array(this.bytes);
  }
  get bitLength() { return this.bytes.length * 8 + this.nbits; }
}

/* ---------- Match finding (hash chains) ----------
 * A 4-byte hash keeps chains short (few collisions) so a modest chain cap
 * still finds the long matches; a separate 3-byte head lookup supplies the
 * closest length-3 match the 4-byte hash cannot see. Per position we keep
 * the longest match and the closest match. */
const HASH_BITS = 18;
const HASH_SIZE = 1 << HASH_BITS;
const HASH3_BITS = 15;
const HASH3_SIZE = 1 << HASH3_BITS;
const MAX_CHAIN = 256;
const WINDOW = 32768;

function hashN(data, i, count) {
  let x = 0x811c9dc5;
  for (let k = 0; k < count; k++) x = Math.imul(x ^ data[i + k], 0x01000193);
  return (Math.imul(x, 2654435761) >>> 14) & (HASH_SIZE - 1);
}

/** Walk one hash chain from position i, returning [bestLen, bestDist, closestLen, closestDist].
 * goodLen: stop early once a match of at least this length is found after
 * at least 16 candidates (0 = never stop early). */
function walkChain(data, head, prev, i, cap, goodLen = 0) {
  const n = data.length;
  const maxLen = Math.min(258, n - i);
  let j = head;
  let best = 0, bestDist = 0;
  let closest = 0, closestDist = 0;
  let steps = 0;
  while (j >= 0 && steps < cap) {
    if (j >= i) { j = prev[j]; continue; }  // head may hold future positions (deepen pass)
    steps++;
    if (i - j > WINDOW) break;
    let len = 0;
    if (best >= 4) {
      if (data[j + best] === data[i + best]) {
        while (len < maxLen && data[j + len] === data[i + len]) len++;
      }
    } else {
      while (len < maxLen && data[j + len] === data[i + len]) len++;
    }
    if (steps === 1) { closest = len; closestDist = i - j; }
    if (len > best) {
      best = len; bestDist = i - j;
      if (best >= 258) break;
      if (goodLen > 0 && best >= goodLen && steps >= 16) break;
    }
    j = prev[j];
  }
  return [best, bestDist, closest, closestDist];
}

const CHEAP_GOOD = 0;   // 0 = no early exit in the cheap scan (deepen re-walks the positions that matter)
function findMatches(data, chainCap = MAX_CHAIN, deepen = true, hashBytes = 6) {
  const n = data.length;
  const S = getScratch(n);
  const head = S.head, head4 = S.head4, head3 = S.head3;
  const prev = S.prev, prev4 = S.prev4;
  const lenA = S.lenA, distA = S.distA, lenB = S.lenB, distB = S.distB;
  head.fill(-1); head4.fill(-1); head3.fill(-1);
  prev.fill(-1); prev4.fill(-1);
  lenA.fill(0); distA.fill(0); lenB.fill(0); distB.fill(0);
  const need = Math.max(4, hashBytes);
  for (let i = 0; i + need <= n; i++) {
    const h = hashN(data, i, hashBytes);
    const h4 = hashN(data, i, 4);
    const h3 = (((data[i] << 10) ^ (data[i + 1] << 5) ^ data[i + 2]) & (HASH3_SIZE - 1));
    const maxLen = Math.min(258, n - i);
    const [best, bestDist, closest, closestDist] = walkChain(data, head[h], prev, i, chainCap, CHEAP_GOOD);
    let b = best, bd = bestDist, c = closest, cd = closestDist;
    let firstJ = head[h];
    // Short-match heads: most recent 4-byte and 3-byte occurrences.
    const heads = hashBytes === 6 ? [head4[h4], head3[h3]] : [head3[h3]];
    for (const jx of heads) {
      if (jx < 0 || i - jx > WINDOW || jx === firstJ) continue;
      let len = 0;
      while (len < maxLen && data[jx + len] === data[i + len]) len++;
      if (len >= 3) {
        if (len > b) { b = len; bd = i - jx; }
        if (c === 0 || i - jx < cd) { c = len; cd = i - jx; }
      }
    }
    if (b >= 3) { lenA[i] = b; distA[i] = bd; }
    if (c >= 3 && (c !== b || cd !== bd)) { lenB[i] = c; distB[i] = cd; }
    prev[i] = head[h];
    head[h] = i;
    prev4[i] = head4[h4];
    head4[h4] = i;
    head3[h3] = i;
  }
  if (deepen) deepenMatches(data, { lenA, distA, lenB, distB }, head, prev, hashBytes);
  return { lenA, distA, lenB, distB };
}

/**
 * Deepen the match arrays where it matters: a cheap lazy parse marks the
 * positions a parse actually starts matches (or emits literals) at; those
 * get a deep chain walk (cap 4096), and a deep match found at p also fills
 * in the shifted matches for the positions it covers (a match of length L
 * at distance D starting at p gives a match of length L-k at distance D
 * starting at p+k). Positions never visited by a parse keep their cheap
 * matches, which is all a parse there would use.
 */
const DEEP_CHAIN = 1024;
const DEEP_GOOD = 48;
function deepenMatches(data, m, head, prev, hashBytes) {
  const n = data.length;
  const { lenA, distA, lenB, distB } = m;
  const lazy = lazyParse(data, m);
  let pos = 0;
  const deepenAt = (p) => {
    if (p + 4 > n) return;
    // prev[p] is the most recent previous occurrence of p's hash (stored by
    // the cheap scan), so the deep walk visits only past positions.
    const [best, bestDist] = walkChain(data, prev[p], prev, p, DEEP_CHAIN, DEEP_GOOD);
    if (best < 3) return;
    if (best > lenA[p]) { lenA[p] = best; distA[p] = bestDist; }
    // Fill in shifted matches for the covered positions.
    for (let k = 1; k < best - 2 && p + k < n; k++) {
      const l = best - k;
      if (l > lenA[p + k]) { lenA[p + k] = l; distA[p + k] = bestDist; }
      if (distB[p + k] === 0 || bestDist < distB[p + k]) { lenB[p + k] = l; distB[p + k] = bestDist; }
    }
  };
  for (let s = 0; s < lazy.kind.length; s++) {
    if (lazy.kind[s] === 1) { deepenAt(pos); pos += lazy.val[s]; }
    else { deepenAt(pos); pos += 1; }
  }
}

/* ---------- Symbol stream ---------- */
// A symbol stream: kind[i] 0 = literal (val[i] = byte), 1 = match (val[i] = length, dist[i] = distance).
function lazyParse(data, m) {
  const n = data.length;
  const kind = [], val = [], dist = [];
  const freqLit = new Int32Array(286);
  const freqDist = new Int32Array(30);
  let i = 0;
  while (i < n) {
    const L = m.lenA[i];
    if (L >= 3) {
      const nextL = i + 1 < n ? m.lenA[i + 1] : 0;
      if (L >= nextL) {
        const s = lenSymOf(L);
        freqLit[s]++; freqDist[distSymOf(m.distA[i])]++;
        kind.push(1); val.push(L); dist.push(m.distA[i]);
        i += L;
        continue;
      }
    }
    freqLit[data[i]]++;
    kind.push(0); val.push(data[i]); dist.push(0);
    i++;
  }
  freqLit[256]++; // end of block
  return { kind, val, dist, freqLit, freqDist };
}

/** Bit costs of literals/lengths/distances under given code lengths. */
function costTables(litLen, distLen) {
  const litCost = new Int32Array(286);
  for (let s = 0; s < 286; s++) litCost[s] = litLen[s];
  const lenCost = new Int32Array(259);
  for (let l = 3; l <= 258; l++) {
    const s = lenSymOf(l);
    const c = s - 257;
    lenCost[l] = litLen[s] + LEN_EXTRA[c] + (l - LEN_BASE[c] > 0 ? 0 : 0);
  }
  const distCost = new Int32Array(WINDOW + 1);
  for (let d = 1; d <= WINDOW; d++) {
    const s = distSymOf(d);
    distCost[d] = distLen[s] + DIST_EXTRA[s];
  }
  return { litCost, lenCost, distCost };
}

/** Optimal (shortest-path) parse under the given cost tables. */
function optimalParse(data, m, costs, allLengths = false) {
  const n = data.length;
  const INF = 1 << 30;
  const S = getScratch(n);
  const cost = S.cost, choiceLen = S.choiceLen, choiceDist = S.choiceDist;
  cost.fill(INF); choiceLen.fill(0); choiceDist.fill(0);
  cost[0] = 0;
  const cand = new Int32Array(32);
  const { litCost, lenCost, distCost } = costs;
  for (let i = 0; i < n; i++) {
    const ci = cost[i];
    if (ci === INF) continue;
    // Literal.
    const lc = ci + litCost[data[i]];
    if (lc < cost[i + 1]) { cost[i + 1] = lc; choiceLen[i + 1] = 0; }
    // Matches: longest and closest candidates.
    for (let k = 0; k < 2; k++) {
      const L = k === 0 ? m.lenA[i] : m.lenB[i];
      const D = k === 0 ? m.distA[i] : m.distB[i];
      if (L < 3 || D === 0) continue;
      if (k === 1 && L === m.lenA[i] && D === m.distA[i]) continue;
      const base = ci + distCost[D];
      if (allLengths) {
        for (let l = 3; l <= L; l++) {
          const at = i + l;
          const c = base + lenCost[l];
          if (c < cost[at]) { cost[at] = c; choiceLen[at] = l; choiceDist[at] = D; }
        }
        continue;
      }
      const nc = candidateLengths(L, cand);
      for (let t = 0; t < nc; t++) {
        const l = cand[t];
        const at = i + l;
        const c = base + lenCost[l];
        if (c < cost[at]) { cost[at] = c; choiceLen[at] = l; choiceDist[at] = D; }
      }
    }
  }
  // Reconstruct the symbol stream by walking back from n.
  const rk = [], rv = [], rd = [];
  const freqLit = new Int32Array(286);
  const freqDist = new Int32Array(30);
  let j = n;
  while (j > 0) {
    const l = choiceLen[j];
    if (l === 0) { rk.push(0); rv.push(data[j - 1]); rd.push(0); j -= 1; }
    else { rk.push(1); rv.push(l); rd.push(choiceDist[j]); j -= l; }
  }
  rk.reverse(); rv.reverse(); rd.reverse();
  for (let i = 0; i < rk.length; i++) {
    if (rk[i] === 0) freqLit[rv[i]]++;
    else { freqLit[lenSymOf(rv[i])]++; freqDist[distSymOf(rd[i])]++; }
  }
  freqLit[256]++;
  return { kind: rk, val: rv, dist: rd, freqLit, freqDist, bits: cost[n] };
}

/* ---------- Block splitting ---------- */
const CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];

/** RLE-encode a code-length sequence; returns {tokens, freq} where a token
 *  is [symbol, extraValue, extraBits]. Uses a small DP over the sequence
 *  with the given per-symbol bit costs (clBits), or uniform cost 7 when
 *  clBits is null (first pass). */
function rleEncode(lengths, clBits) {
  const N = lengths.length;
  const cost = (s) => (clBits ? clBits[s] : 7);
  const INF = 1 << 30;
  const dp = new Int32Array(N + 1).fill(INF);
  const step = new Int32Array(N + 1); // how many lengths this step covers
  const tok = new Int32Array(N + 1);  // token symbol used
  const ext = new Int32Array(N + 1);  // extra value
  dp[0] = 0;
  for (let i = 0; i < N; i++) {
    if (dp[i] === INF) continue;
    const v = lengths[i];
    // Emit v literally.
    const c1 = dp[i] + cost(v);
    if (c1 < dp[i + 1]) { dp[i + 1] = c1; step[i + 1] = 1; tok[i + 1] = v; ext[i + 1] = 0; }
    // Runs of zeros.
    if (v === 0) {
      let r = 0;
      while (i + r < N && lengths[i + r] === 0) r++;
      for (let use = 3; use <= Math.min(r, 138); use++) {
        let c, sym, e;
        if (use <= 10) { sym = 17; e = use - 3; c = dp[i] + cost(17) + 3; }
        else { sym = 18; e = use - 11; c = dp[i] + cost(18) + 7; }
        if (c < dp[i + use]) { dp[i + use] = c; step[i + use] = use; tok[i + use] = sym; ext[i + use] = e; }
      }
    } else {
      // Repeats of the same nonzero length (first one emitted literally above).
      let r = 0;
      while (i + 1 + r < N && lengths[i + 1 + r] === v) r++;
      for (let use = 3; use <= Math.min(r, 6); use++) {
        const c = dp[i + 1] + cost(16) + 2;
        if (c < dp[i + 1 + use]) { dp[i + 1 + use] = c; step[i + 1 + use] = use; tok[i + 1 + use] = 16; ext[i + 1 + use] = use - 3; }
      }
    }
  }
  // Reconstruct.
  const tokens = [];
  const freq = new Int32Array(19);
  let i = N;
  const rev = [];
  while (i > 0) {
    const t = tok[i];
    if (t === 16 || t === 17 || t === 18) rev.push([t, ext[i], t === 16 ? 2 : t === 17 ? 3 : 7]);
    else rev.push([t, 0, 0]);
    i -= step[i];
  }
  rev.reverse();
  for (const [s, e, eb] of rev) { tokens.push([s, e, eb]); freq[s]++; }
  return { tokens, freq, bits: dp[N] };
}

/** Exact bit cost of a block's dynamic header + data, given its frequencies. */
function blockBits(kind, val, dist, start, end) {
  const freqLit = new Int32Array(286);
  const freqDist = new Int32Array(30);
  for (let i = start; i < end; i++) {
    if (kind[i] === 0) freqLit[val[i]]++;
    else { freqLit[lenSymOf(val[i])]++; freqDist[distSymOf(dist[i])]++; }
  }
  freqLit[256]++;
  const litLen = huffmanLengths(freqLit, 15);
  const distLen = huffmanLengths(freqDist, 15);
  if (!litLen || !distLen) return null;
  // Distance alphabet with no matches: force two 1-bit codes.
  let distCount = 0;
  for (let s = 0; s < 30; s++) if (freqDist[s] > 0) distCount++;
  if (distCount === 0) { distLen[0] = 1; distLen[1] = 1; }
  else if (distCount === 1) {
    for (let s = 0; s < 30; s++) if (freqDist[s] === 0) { distLen[s] = 1; break; }
  }
  let litCount = 286;
  while (litCount > 257 && litLen[litCount - 1] === 0) litCount--;
  let dCount = 30;
  while (dCount > 1 && distLen[dCount - 1] === 0) dCount--;
  const all = new Uint8Array(litCount + dCount);
  all.set(litLen.subarray(0, litCount), 0);
  all.set(distLen.subarray(0, dCount), litCount);
  const first = rleEncode(all, null);
  const clLen = huffmanLengths(first.freq, 7);
  if (!clLen) return null;
  const second = rleEncode(all, clLen);
  const clLen2 = huffmanLengths(second.freq, 7);
  if (!clLen2) return null;
  // The code-length code needs at least two symbols to be a complete code.
  let clUsed = 0;
  for (let s = 0; s < 19; s++) if (clLen2[s] > 0) clUsed++;
  if (clUsed === 1) {
    for (let s = 0; s < 19; s++) if (clLen2[s] === 0) { clLen2[s] = 1; break; }
  }
  // HCLEN: entries of CL_ORDER with a nonzero length, at least 4.
  let clCount = 19;
  while (clCount > 4 && clLen2[CL_ORDER[clCount - 1]] === 0) clCount--;
  let bits = 3 + 5 + 5 + 4 + clCount * 3 + second.bits;
  // Data bits.
  const litC = canonicalCodes(litLen);
  const distC = canonicalCodes(distLen);
  for (let i = start; i < end; i++) {
    if (kind[i] === 0) bits += litLen[val[i]];
    else {
      const s = lenSymOf(val[i]);
      const c = s - 257;
      bits += litLen[s] + LEN_EXTRA[c];
      const ds = distSymOf(dist[i]);
      bits += distLen[ds] + DIST_EXTRA[ds];
    }
  }
  bits += litLen[256]; // end of block
  return { bits, litLen, distLen, litCount, dCount, clLen: clLen2, clCount, tokens: second.tokens };
}

/** Greedy midpoint block splitting on the symbol stream. */
function splitBlocks(sym) {
  const { kind, val, dist } = sym;
  let blocks = [[0, kind.length]];
  const MAX_BLOCKS = 16;
  for (;;) {
    if (blocks.length >= MAX_BLOCKS) break;
    let bestGain = 0, bestIdx = -1, bestSplit = -1;
    let bestParts = null;
    for (let b = 0; b < blocks.length; b++) {
      const [s, e] = blocks[b];
      if (e - s < 8192) continue; // too small to split profitably
      const whole = blockBits(kind, val, dist, s, e);
      if (!whole) continue;
      const mid = s + ((e - s) >> 1);
      const left = blockBits(kind, val, dist, s, mid);
      const right = blockBits(kind, val, dist, mid, e);
      if (!left || !right) continue;
      const gain = whole.bits - left.bits - right.bits;
      if (gain > bestGain) { bestGain = gain; bestIdx = b; bestSplit = mid; bestParts = [left, right, whole]; }
    }
    if (bestIdx < 0 || bestGain <= 0) break;
    const [s, e] = blocks[bestIdx];
    blocks.splice(bestIdx, 1, [s, bestSplit], [bestSplit, e]);
  }
  return blocks;
}

/** Emit the symbol stream as a raw DEFLATE stream (dynamic blocks). */
function emitDeflate(sym, blocks) {
  const { kind, val, dist } = sym;
  const w = new BitWriter();
  for (let b = 0; b < blocks.length; b++) {
    const [s, e] = blocks[b];
    const last = b === blocks.length - 1;
    const info = blockBits(kind, val, dist, s, e);
    if (!info) return null;
    const { litLen, distLen, litCount, dCount, clLen, clCount, tokens } = info;
    w.write(last ? 1 : 0, 1);
    w.write(2, 2); // dynamic Huffman
    w.write(litCount - 257, 5);
    w.write(dCount - 1, 5);
    w.write(clCount - 4, 4);
    for (let i = 0; i < clCount; i++) w.write(clLen[CL_ORDER[i]], 3);
    const clC = canonicalCodes(clLen);
    for (const [t, ev, eb] of tokens) {
      w.writeCode(clC.codes[t], clLen[t]);
      if (eb > 0) w.write(ev, eb);
    }
    const litC = canonicalCodes(litLen);
    const distC = canonicalCodes(distLen);
    for (let i = s; i < e; i++) {
      if (kind[i] === 0) w.writeCode(litC.codes[val[i]], litLen[val[i]]);
      else {
        const ls = lenSymOf(val[i]);
        const c = ls - 257;
        w.writeCode(litC.codes[ls], litLen[ls]);
        if (LEN_EXTRA[c] > 0) w.write(val[i] - LEN_BASE[c], LEN_EXTRA[c]);
        const ds = distSymOf(dist[i]);
        w.writeCode(distC.codes[ds], distLen[ds]);
        if (DIST_EXTRA[ds] > 0) w.write(dist[i] - DIST_BASE[ds], DIST_EXTRA[ds]);
      }
    }
    w.writeCode(litC.codes[256], litLen[256]);
  }
  return w.finish();
}

/** Debug: intermediate statistics for one stream (not used by the entry). */
export const internals = { findMatches, lazyParse, huffmanLengths, costTables, optimalParse, splitBlocks, emitDeflate, lenSymOf, distSymOf };
export function deflateDebug(data) {
  const n = data.length;
  const m = findMatches(data);
  let totA = 0, cntA = 0, totB = 0, cntB = 0;
  for (let i = 0; i < n; i++) { if (m.lenA[i] >= 3) { totA += m.lenA[i]; cntA++; } if (m.lenB[i] >= 3) { totB += m.lenB[i]; cntB++; } }
  const lazy = lazyParse(data, m);
  const litLen0 = huffmanLengths(lazy.freqLit, 15);
  const distLen0 = huffmanLengths(lazy.freqDist, 15);
  const costs0 = costTables(litLen0, distLen0);
  const dp1 = optimalParse(data, m, costs0);
  const litLen1 = huffmanLengths(dp1.freqLit, 15);
  const distLen1 = huffmanLengths(dp1.freqDist, 15);
  const costs1 = costTables(litLen1, distLen1);
  const dp2 = optimalParse(data, m, costs1);
  const blocks1 = splitBlocks(dp1);
  const blocks2 = splitBlocks(dp2);
  let matches = 0, matchBytes = 0, lits = 0;
  for (let i = 0; i < dp2.kind.length; i++) { if (dp2.kind[i] === 1) { matches++; matchBytes += dp2.val[i]; } else lits++; }
  return {
    n, positionsWithMatch: cntA, avgLongest: cntA ? (totA / cntA).toFixed(1) : 0,
    lazySymbols: lazy.kind.length, lazyBits: null,
    dp1bits: dp1.bits, dp2bits: dp2.bits,
    dp2Symbols: dp2.kind.length, dp2matches: matches, dp2matchBytes: matchBytes, dp2lits: lits,
    blocks1: blocks1.length, blocks2: blocks2.length,
    emit1: emitDeflate(dp1, blocks1)?.length, emit2: emitDeflate(dp2, blocks2)?.length,
  };
}

/** The zlib stream for `data`, or null on any internal failure. */
export function deflateOptimal(data) {
  if (!(data instanceof Uint8Array)) data = new Uint8Array(data);
  const n = data.length;
  if (n < 64) return null; // let the caller use zlib for tiny inputs
  const m = findMatches(data);
  // Pass 0: lazy parse for initial statistics.
  const lazy = lazyParse(data, m);
  let litLen = huffmanLengths(lazy.freqLit, 15);
  let distLen = huffmanLengths(lazy.freqDist, 15);
  if (!litLen || !distLen) return null;
  if (lazy.freqDist.every((x) => x === 0)) { distLen[0] = 1; distLen[1] = 1; }
  let best = null;
  let bestBytes = Infinity;
  // Two optimal-parse rounds with refined costs; keep the smaller stream.
  for (let round = 0; round < 2; round++) {
    const costs = costTables(litLen, distLen);
    const parsed = optimalParse(data, m, costs);
    const blocks = splitBlocks(parsed);
    const raw = emitDeflate(parsed, blocks);
    if (raw === null) return null;
    if (raw.length < bestBytes) { bestBytes = raw.length; best = raw; }
    // Refine the cost model from this parse for the next round.
    litLen = huffmanLengths(parsed.freqLit, 15);
    distLen = huffmanLengths(parsed.freqDist, 15);
    if (!litLen || !distLen) break;
    if (parsed.freqDist.every((x) => x === 0)) { distLen[0] = 1; distLen[1] = 1; }
  }
  if (best === null) return null;
  const out = new Uint8Array(2 + best.length + 4);
  out[0] = 0x78; out[1] = 0x9c;
  out.set(best, 2);
  const a = adler32(data);
  out[2 + best.length] = (a >>> 24) & 0xff;
  out[3 + best.length] = (a >>> 16) & 0xff;
  out[4 + best.length] = (a >>> 8) & 0xff;
  out[5 + best.length] = a & 0xff;
  return out;
}
