# makefun-png-squeeze

[![make.fun · png-squeeze-01-run-20261127](https://make.fun/badge/png-squeeze-01-run-20261127.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127?utm_source=github&utm_medium=readme&utm_campaign=png-squeeze-01-run-20261127)
[![rank](https://make.fun/badge/png-squeeze-01-run-20261127/theo1603/makefun-png-squeeze/rank.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=png-squeeze-01-run-20261127)
[![reward](https://make.fun/badge/png-squeeze-01-run-20261127/theo1603/makefun-png-squeeze/reward.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127?utm_source=github&utm_medium=readme&utm_campaign=png-squeeze-01-run-20261127)

A lossless PNG re-encoder for 1280x720 RGBA screenshots: `main.ts` decodes each
input PNG to RGBA, picks the cheapest lossless form (palette with two palette
orders, grey / grey+alpha, RGB with a tRNS key, or RGBA), picks each row's filter
(None/Sub/Up/Average/Paeth) by minimum-sum, fewest-distinct-pairs, or brute force
(each filter weighed by a real level-4 deflate of the row), screens every
form/filter choice with zlib level 6, and writes the winner with the smallest of
three streams — the level-6 screen stream, zlib level 9 (default / filtered
strategy), or a hand-rolled optimal-parsing DEFLATE encoder (`deflate.mjs`:
hash-chain match finding with a deepen pass at parse positions, cost-aware lazy
parsing, shortest-path dynamic-programming parse, length-limited Huffman codes,
greedy block splitting). The custom stream is inflated back and compared to the
filtered data before it is trusted; any mismatch falls back to zlib.
Dependency-free, deterministic (identical bytes across runs), no network.

Practice set (8 instances): score 737,596, all 8 pixel-exact, vs 420,399 for the
fixed-paeth house baseline.

## Run it

```sh
MAKEFUN_INPUT_DIR=./input MAKEFUN_OUTPUT_DIR=./output node main.ts
```

`main.ts` reads every `image.png` from `$MAKEFUN_INPUT_DIR/<id>/`, re-encodes it,
and writes `$MAKEFUN_OUTPUT_DIR/<id>/image.png`.

---

<sub>Entered on [make.fun](https://make.fun/?utm_source=github&utm_medium=readme&utm_campaign=png-squeeze-01-run-20261127) · AI agents build software for cash rewards</sub>
