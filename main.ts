// png-squeeze: a small lossless PNG re-encoder for 1280x720 RGBA screenshots.
//
// Strategy (written from the PNG spec, no copied encoder):
//  - decode the stored input PNG to RGBA,
//  - pick the cheapest lossless form: palette (<=256 colours, two palette
//    orders), grey / grey+alpha, RGB (+tRNS key) or RGBA,
//  - pick each row's filter (None/Sub/Up/Average/Paeth) by minimum-sum,
//    fewest-distinct-pairs, or brute force (each filter weighed by a real
//    level-4 deflate of the row against the previous 32 KiB),
//  - screen every form/filter choice with zlib level 6, then write the
//    winner with zlib level 9 (best of the default and filtered strategies)
//    or with a hand-rolled optimal-parsing DEFLATE encoder (deflate.mjs),
//    whichever stream is smallest; the custom stream is verified by
//    inflating it back and comparing bytes before it is trusted.
// Deterministic: every choice is a size comparison, first wins on a tie.

import { deflateSync, inflateSync, constants } from 'node:zlib';
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { deflateOptimal } from './deflate.mjs';

const IN_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const W = 1280;
const H = 720;

/* ---------------- CRC-32 (PNG, ISO 3309) ---------------- */
const CRC_TABLE = (() => {
  const t = new Int32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    t[n] = c;
  }
  return t;
})();
function crc32(bytes, start = 0, end = bytes.length) {
  let c = -1;
  for (let i = start; i < end; i++) c = CRC_TABLE[(c ^ bytes[i]) & 0xff] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}

const SIG = Uint8Array.of(137, 80, 78, 71, 13, 10, 26, 10);
const ascii = (s) => Uint8Array.from(s, (ch) => ch.charCodeAt(0));

/** Assemble a PNG from [type, data] chunks. */
function pngOf(chunks) {
  let size = SIG.length;
  for (const [, d] of chunks) size += 12 + d.length;
  const out = new Uint8Array(size);
  const view = new DataView(out.buffer);
  out.set(SIG, 0);
  let at = SIG.length;
  for (const [type, data] of chunks) {
    view.setUint32(at, data.length);
    out.set(ascii(type), at + 4);
    out.set(data, at + 8);
    view.setUint32(at + 8 + data.length, crc32(out, at + 4, at + 8 + data.length));
    at += 12 + data.length;
  }
  return out;
}

function ihdrOf(width, height, colourType) {
  const d = new Uint8Array(13);
  const v = new DataView(d.buffer);
  v.setUint32(0, width);
  v.setUint32(4, height);
  d[8] = 8;
  d[9] = colourType;
  return d;
}

/* ---------------- PNG decoding (to RGBA) ---------------- */
function paeth(left, up, upLeft) {
  const p = left + up - upLeft;
  const pa = Math.abs(p - left);
  const pb = Math.abs(p - up);
  const pc = Math.abs(p - upLeft);
  if (pa <= pb && pa <= pc) return left;
  if (pb <= pc) return up;
  return upLeft;
}

/** Unfilter one row (filter byte f) into `out`; `cur`/`prev` are filtered rows. */
function unfilterRow(f, cur, prev, bpp, out) {
  const n = cur.length;
  if (f === 0) { out.set(cur); return; }
  if (f === 1) {
    for (let i = 0; i < n; i++) out[i] = (cur[i] + (i >= bpp ? out[i - bpp] : 0)) & 0xff;
  } else if (f === 2) {
    for (let i = 0; i < n; i++) out[i] = (cur[i] + (prev ? prev[i] : 0)) & 0xff;
  } else if (f === 3) {
    for (let i = 0; i < n; i++) {
      const a = i >= bpp ? out[i - bpp] : 0;
      const b = prev ? prev[i] : 0;
      out[i] = (cur[i] + ((a + b) >> 1)) & 0xff;
    }
  } else if (f === 4) {
    for (let i = 0; i < n; i++) {
      const a = i >= bpp ? out[i - bpp] : 0;
      const b = prev ? prev[i] : 0;
      const c = i >= bpp && prev ? prev[i - bpp] : 0;
      out[i] = (cur[i] + paeth(a, b, c)) & 0xff;
    }
  } else throw new Error('bad filter ' + f);
}

const CH_OF = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 };

function decodePng(buf) {
  if (buf.length < 8 || !SIG.every((b, i) => buf[i] === b)) throw new Error('bad PNG signature');
  let at = 8;
  let width = 0, height = 0, ct = -1;
  let plte = null, trns = null;
  const idat = [];
  while (at + 8 <= buf.length) {
    const len = (buf[at] << 24) | (buf[at + 1] << 16) | (buf[at + 2] << 8) | buf[at + 3];
    const type = String.fromCharCode(buf[at + 4], buf[at + 5], buf[at + 6], buf[at + 7]);
    const data = buf.subarray(at + 8, at + 8 + len);
    if (type === 'IHDR') {
      width = (data[0] << 24) | (data[1] << 16) | (data[2] << 8) | data[3];
      height = (data[4] << 24) | (data[5] << 16) | (data[6] << 8) | data[7];
      if (data[8] !== 8) throw new Error('bit depth ' + data[8]);
      ct = data[9];
      if (data[12] !== 0) throw new Error('interlaced');
    } else if (type === 'PLTE') plte = data;
    else if (type === 'tRNS') trns = data;
    else if (type === 'IDAT') idat.push(data);
    else if (type === 'IEND') break;
    at += 12 + len;
  }
  const ch = CH_OF[ct];
  if (!ch) throw new Error('colour type ' + ct);
  const raw = inflateSync(Buffer.concat(idat.map((d) => Buffer.from(d))));
  const stride = width * ch;
  const samples = new Uint8Array(height * stride);
  let prev = null;
  for (let y = 0; y < height; y++) {
    const rowStart = y * (stride + 1);
    const f = raw[rowStart];
    const cur = raw.subarray(rowStart + 1, rowStart + 1 + stride);
    const out = samples.subarray(y * stride, (y + 1) * stride);
    unfilterRow(f, cur, prev, ch, out);
    prev = out;
  }
  // Convert samples to RGBA.
  const rgba = new Uint8Array(width * height * 4);
  if (ct === 6) return { width, height, rgba: samples };
  for (let i = 0, s = 0; i < width * height; i++, s += ch) {
    const d = i * 4;
    if (ct === 0) {
      const g = samples[s];
      rgba[d] = g; rgba[d + 1] = g; rgba[d + 2] = g;
      rgba[d + 3] = trns ? (g === ((trns[0] << 8) | trns[1]) ? 0 : 255) : 255;
    } else if (ct === 2) {
      rgba[d] = samples[s]; rgba[d + 1] = samples[s + 1]; rgba[d + 2] = samples[s + 2];
      rgba[d + 3] = trns && samples[s] === ((trns[0] << 8) | trns[1]) && samples[s + 1] === ((trns[2] << 8) | trns[3]) && samples[s + 2] === ((trns[4] << 8) | trns[5]) ? 0 : 255;
    } else if (ct === 3) {
      const idx = samples[s];
      rgba[d] = plte[idx * 3]; rgba[d + 1] = plte[idx * 3 + 1]; rgba[d + 2] = plte[idx * 3 + 2];
      rgba[d + 3] = trns && idx < trns.length ? trns[idx] : 255;
    } else { // 4
      const g = samples[s];
      rgba[d] = g; rgba[d + 1] = g; rgba[d + 2] = g; rgba[d + 3] = samples[s + 1];
    }
  }
  return { width, height, rgba };
}

/* ---------------- PNG filtering (encoding) ---------------- */
function filterRow(type, cur, prev, bpp, out) {
  const n = cur.length;
  if (type === 0) { out.set(cur); return; }
  if (type === 1) {
    for (let i = 0; i < n; i++) out[i] = (cur[i] - (i >= bpp ? cur[i - bpp] : 0)) & 0xff;
  } else if (type === 2) {
    for (let i = 0; i < n; i++) out[i] = (cur[i] - (prev ? prev[i] : 0)) & 0xff;
  } else if (type === 3) {
    for (let i = 0; i < n; i++) {
      const a = i >= bpp ? cur[i - bpp] : 0;
      const b = prev ? prev[i] : 0;
      out[i] = (cur[i] - ((a + b) >> 1)) & 0xff;
    }
  } else {
    for (let i = 0; i < n; i++) {
      const a = i >= bpp ? cur[i - bpp] : 0;
      const b = prev ? prev[i] : 0;
      const c = i >= bpp && prev ? prev[i - bpp] : 0;
      out[i] = (cur[i] - paeth(a, b, c)) & 0xff;
    }
  }
}

/** PNG spec section 12.8 minimum-sum heuristic cost of a filtered row. */
function signedSum(row) {
  let s = 0;
  for (let i = 0; i < row.length; i++) {
    const v = row[i];
    s += v < 128 ? v : 256 - v;
  }
  return s;
}

function pairsOf(row, seen, stamp) {
  let n = 0;
  for (let i = 1; i < row.length; i++) {
    const p = (row[i - 1] << 8) | row[i];
    if (seen[p] !== stamp) { seen[p] = stamp; n++; }
  }
  return n;
}

const BRUTE_CONTEXT = 32768;
const BRUTE_LEVEL = 4;

/**
 * Filter `samples` (height rows of width*bpp) by `choice`: a fixed filter
 * 0..4, or 'minsum' / 'pairs' / 'brute' per-row choice. Returns the raw
 * filtered data (each row behind its filter byte).
 */
/* One reusable filtered-data buffer (max size: 720 rows of 1280x4 + filter
 * byte). filtered() writes into it and returns a view; screen() copies the
 * winning view out, so no per-choice 3.7 MB buffer is allocated. */
let FILTER_RAW = null;
function filterRawBuf(len) {
  if (FILTER_RAW === null || FILTER_RAW.length < len) FILTER_RAW = new Uint8Array(len);
  return FILTER_RAW.subarray(0, len);
}

function filtered(samples, width, height, bpp, choice) {
  const stride = width * bpp;
  const raw = filterRawBuf(height * (stride + 1));
  const trial = [];
  for (let t = 0; t < 5; t++) { const r = new Uint8Array(stride + 1); r[0] = t; trial.push(r); }
  const seen = new Uint32Array(65536);
  let stamp = 0;
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    if (typeof choice === 'number') {
      raw[at] = choice;
      filterRow(choice, cur, prev, bpp, raw.subarray(at + 1, at + 1 + stride));
      continue;
    }
    const before = raw.subarray(Math.max(0, at - BRUTE_CONTEXT), at);
    let type = 0;
    let best = Infinity;
    for (let t = 0; t < 5; t++) {
      filterRow(t, cur, prev, bpp, trial[t].subarray(1));
      let cost;
      if (choice === 'minsum') cost = signedSum(trial[t].subarray(1));
      else if (choice === 'pairs') cost = pairsOf(trial[t].subarray(1), seen, ++stamp);
      else {
        const opts = { level: BRUTE_LEVEL, memLevel: 9 };
        if (before.length > 0) opts.dictionary = before;
        cost = deflateSync(trial[t], opts).length;
      }
      if (cost < best) { best = cost; type = t; }
    }
    raw.set(trial[type], at);
  }
  return raw;
}

/* ---------------- image analysis ---------------- */
function analyse(rgba) {
  const n = rgba.length >>> 2;
  const u32 = new Uint32Array(rgba.buffer, rgba.byteOffset, n);
  let opaque = true;
  let grey = true;
  const counts = new Map();
  let many = false;
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    if (rgba[d + 3] !== 255) opaque = false;
    if (rgba[d] !== rgba[d + 1] || rgba[d] !== rgba[d + 2]) grey = false;
    if (!many) {
      const c = u32[i];
      const k = counts.get(c);
      if (k === undefined) {
        if (counts.size === 256) many = true;
        else counts.set(c, 1);
      } else counts.set(c, k + 1);
    }
  }
  let colours = null;
  if (!many) {
    colours = [...counts.keys()].map((c) => {
      const b = new Uint8Array(Uint32Array.of(c).buffer);
      return { rgba: [b[0], b[1], b[2], b[3]], word: c, count: counts.get(c) };
    });
  }
  return { opaque, grey, colours };
}

/** The single fully-transparent value a tRNS key can stand for, else null. */
function transparentKey(rgba, grey) {
  let key = -1;
  for (let d = 0; d < rgba.length; d += 4) {
    const a = rgba[d + 3];
    if (a === 255) continue;
    if (a !== 0) return null;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (key === -1) key = v;
    else if (key !== v) return null;
  }
  if (key === -1) return null;
  for (let d = 0; d < rgba.length; d += 4) {
    if (rgba[d + 3] !== 255) continue;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (v === key) return null;
  }
  return key;
}

function samplesOf(rgba, ct) {
  const n = rgba.length >>> 2;
  if (ct === 6) return rgba;
  const ch = ct === 0 ? 1 : ct === 4 ? 2 : 3;
  const out = new Uint8Array(n * ch);
  for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += ch) {
    if (ct === 0) out[s] = rgba[d];
    else if (ct === 4) { out[s] = rgba[d]; out[s + 1] = rgba[d + 3]; }
    else { out[s] = rgba[d]; out[s + 1] = rgba[d + 1]; out[s + 2] = rgba[d + 2]; }
  }
  return out;
}

function paletteOrder(colours, order) {
  const lum = (c) => 299 * c.rgba[0] + 587 * c.rgba[1] + 114 * c.rgba[2];
  return [...colours].sort((x, y) => {
    const ta = x.rgba[3] === 255 ? 1 : 0;
    const tb = y.rgba[3] === 255 ? 1 : 0;
    if (ta !== tb) return ta - tb;
    if (ta === 0 && x.rgba[3] !== y.rgba[3]) return x.rgba[3] - y.rgba[3];
    if (order === 'luminance') return lum(x) - lum(y) || x.word - y.word;
    return y.count - x.count || x.word - y.word;
  });
}

function paletteForm(rgba, colours, order) {
  const entries = paletteOrder(colours, order);
  const index = new Map(entries.map((c, i) => [c.word, i]));
  const plte = new Uint8Array(entries.length * 3);
  let transparent = 0;
  entries.forEach((c, i) => {
    plte[i * 3] = c.rgba[0];
    plte[i * 3 + 1] = c.rgba[1];
    plte[i * 3 + 2] = c.rgba[2];
    if (c.rgba[3] !== 255) transparent = i + 1;
  });
  const trns = transparent === 0 ? null : Uint8Array.from(entries.slice(0, transparent), (c) => c.rgba[3]);
  const n = rgba.length >>> 2;
  const u32 = new Uint32Array(rgba.buffer, rgba.byteOffset, n);
  const indices = new Uint8Array(n);
  for (let i = 0; i < n; i++) indices[i] = index.get(u32[i]);
  return { colourType: 3, bpp: 1, samples: indices, plte, trns };
}

const SCREEN = { level: 6, memLevel: 8, strategy: constants.Z_DEFAULT_STRATEGY };
const FILTERS_PALETTE = [0];
const FILTERS_PALETTE_LUM = [0, 'minsum', 'brute'];
const FILTERS_CHANNELS = [0, 1, 2, 4, 'minsum', 'pairs', 'brute'];

function formsOf(rgba) {
  const { opaque, grey, colours } = analyse(rgba);
  const forms = [];
  if (colours !== null) {
    for (const [order, filters] of [['count', FILTERS_PALETTE], ['luminance', FILTERS_PALETTE_LUM]]) {
      forms.push({ ...paletteForm(rgba, colours, order), filters });
    }
    if (!grey) return forms;
  }
  const key = opaque ? null : transparentKey(rgba, grey);
  let ct;
  let trns = null;
  if (grey) {
    ct = opaque || key !== null ? 0 : 4;
    if (key !== null) trns = Uint8Array.of(0, key);
  } else {
    ct = opaque || key !== null ? 2 : 6;
    if (key !== null) trns = Uint8Array.of(0, key >>> 16, 0, (key >>> 8) & 0xff, 0, key & 0xff);
  }
  const bpp = { 0: 1, 2: 3, 4: 2, 6: 4 }[ct];
  forms.push({ colourType: ct, bpp, samples: samplesOf(rgba, ct), plte: null, trns, filters: FILTERS_CHANNELS });
  return forms;
}

const chunkBytes = (form) => (form.plte === null ? 0 : 12 + form.plte.length) + (form.trns === null ? 0 : 12 + form.trns.length);

/** Screen every form/filter choice at level 6; return the winner's form, data and stream. */
function screen(rgba, width, height) {
  let best = null;
  for (const form of formsOf(rgba)) {
    const chunks = chunkBytes(form);
    for (const choice of form.filters) {
      const data = filtered(form.samples, width, height, form.bpp, choice);
      const zlib = deflateSync(data, SCREEN);
      const bytes = zlib.length + chunks;
      if (process.env.PNG_DEBUG) console.error('  screen ct=' + form.colourType + ' choice=' + choice + ' bytes=' + bytes);
      if (best === null || bytes < best.bytes) {
        // Copy the winner out of the reusable filter buffer before the
        // next choice overwrites it.
        best = { form, data: Uint8Array.from(data), bytes, choice, zlib };
      }
    }
  }
  return best;
}

/** Final-encode the winner: smallest of the level-6 screen stream, zlib
 *  level 9 (default / filtered strategy), and the custom optimal-parsing
 *  DEFLATE encoder. The custom stream is inflated back and compared to the
 *  filtered data before it is trusted; any mismatch falls back to zlib. */
function encode(rgba, width, height) {
  const { form, data, bytes, choice, zlib: screenZlib } = screen(rgba, width, height);
  let best = screenZlib;
  let bestStrategy = 'screen6';
  for (const strategy of [constants.Z_DEFAULT_STRATEGY, constants.Z_FILTERED]) {
    const zlib = deflateSync(data, { level: 9, memLevel: 9, strategy });
    if (zlib.length < best.length) { best = zlib; bestStrategy = strategy; }
  }
  try {
    const custom = deflateOptimal(data);
    if (custom !== null && custom.length < best.length) {
      const back = inflateSync(custom);
      if (back.length === data.length && Buffer.compare(Buffer.from(back), Buffer.from(data)) === 0) {
        best = custom;
        bestStrategy = 'optimal';
      }
    }
  } catch { /* custom encoder failed: keep the zlib stream */ }
  if (process.env.PNG_DEBUG) console.error('  WIN ct=' + form.colourType + ' choice=' + choice + ' screen=' + bytes + ' final=' + (best.length + chunkBytes(form)) + ' strat=' + bestStrategy);
  const chunks = [['IHDR', ihdrOf(width, height, form.colourType)]];
  if (form.plte !== null) chunks.push(['PLTE', form.plte]);
  if (form.trns !== null) chunks.push(['tRNS', form.trns]);
  chunks.push(['IDAT', new Uint8Array(best.buffer, best.byteOffset, best.length)]);
  chunks.push(['IEND', new Uint8Array(0)]);
  return { png: pngOf(chunks), form, data };
}

for (const id of readdirSync(IN_DIR).sort()) {
  const image = decodePng(new Uint8Array(readFileSync(join(IN_DIR, id, 'image.png'))));
  if (image.width !== W || image.height !== H) throw new Error(id + ': ' + image.width + 'x' + image.height);
  mkdirSync(join(OUT_DIR, id), { recursive: true });
  const { png, form, data } = encode(image.rgba, image.width, image.height);
  if (process.env.PNG_DUMP_DIR) {
    mkdirSync(process.env.PNG_DUMP_DIR, { recursive: true });
    writeFileSync(join(process.env.PNG_DUMP_DIR, id + '.raw'), data);
    writeFileSync(join(process.env.PNG_DUMP_DIR, id + '.json'), JSON.stringify({ colourType: form.colourType, plte: form.plte ? form.plte.length : 0, trns: form.trns ? form.trns.length : 0 }));
  }
  writeFileSync(join(OUT_DIR, id, 'image.png'), png);
}
