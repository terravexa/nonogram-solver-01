// Nonogram solver — original implementation.
// Reads /input/<id>/puzzle.txt for i001..i010 and writes /output/<id>/solution.txt.
// Method: exact line solving by prefix/suffix placement DP, constraint propagation
// over rows and columns, then depth-first search branching on whole line placements
// of the most constrained line. Work is budgeted by search nodes (never by the
// wall clock), so two executions are byte-identical.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// Cell states: 0 = unknown, 1 = filled, 2 = empty.
const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// Placement enumeration is capped; beyond the cap we branch on a single cell.
const PLACEMENT_ENUM_MAX = 5000;

// Deterministic search-node budgets per puzzle, keyed by the longer side.
// Small puzzles are solved by search; medium ones get a real chance; large
// ones are capped hard so the whole set stays far inside the 60 s wall
// (a timed-out run scores nothing on any puzzle).
function nodeBudget(longSide) {
  if (longSide <= 30) return 40000;
  if (longSide <= 50) return 1500;
  return 600;
}

// Deterministic probing budget (trial propagations) per puzzle. Probing
// forces many cells on small puzzles and almost none on large dense ones,
// and each trial costs a full propagation, so only small puzzles probe.
function probeBudget(longSide) {
  if (longSide <= 30) return 20000;
  return 0;
}

// Deterministic work budget: every trial propagation (a placement tried, a
// probe, a cell branch) costs one unit. The node budget alone cannot bound
// the time, because one search node can try thousands of placements, each
// with its own propagation, without spending a node.
function workBudget(longSide) {
  if (longSide <= 30) return 30000;
  if (longSide <= 50) return 700;
  return 400;
}

// ---------------------------------------------------------------------------
// Puzzle parsing
// ---------------------------------------------------------------------------
export function parsePuzzle(text) {
  const raw = text.split('\n');
  const [w, h] = raw[0].trim().split(/\s+/).map(Number);
  const clues = [];
  for (let i = 1; i < raw.length && clues.length < h + w; i++) {
    const line = raw[i].trim();
    if (line === '' || line === '0') {
      clues.push([]);
    } else {
      clues.push(line.split(/\s+/).map(Number));
    }
  }
  while (clues.length < h + w) clues.push([]);
  return { w, h, rowClues: clues.slice(0, h), colClues: clues.slice(h, h + w) };
}

// Scratch buffers reused across line solves so propagation does not allocate
// on every call. One Scratch is shared by a Puzzle; solveLine and
// countPlacements never run re-entrantly, so sharing is safe.
export class Scratch {
  constructor(maxN, maxM) {
    this.pref = new Uint8Array((maxM + 1) * (maxN + 1));
    this.suff = new Uint8Array((maxM + 1) * (maxN + 1));
    this.fillOk = new Uint16Array(maxN + 1);
    this.canEmpty = new Uint8Array(maxN);
    this.canFill = new Uint8Array(maxN);
    this.cnt = new Uint32Array((maxM + 1) * (maxN + 1));
    // Forward/backward placement-count DPs for per-cell split statistics.
    this.fwd = new Float64Array((maxM + 1) * (maxN + 1));
    this.bwd = new Float64Array((maxM + 1) * (maxN + 1));
    this.fillCnt = new Float64Array(maxN);
    this.emptyCnt = new Float64Array(maxN);
    this.diff = new Int16Array(maxN + 1);
  }
}

// ---------------------------------------------------------------------------
// Line solving. `line` is a Uint8Array of length n with UNKNOWN/FILLED/EMPTY.
// Returns false on contradiction, otherwise applies every forced deduction
// (a cell forced in all consistent placements) and returns true.
// `changed` is filled with the indices whose value this call set.
// ---------------------------------------------------------------------------
// Dev-only call counter (reported on stderr when NONO_DEBUG is set).
let solveLineCalls = 0;
export function getSolveLineCalls() { return solveLineCalls; }

export function solveLine(clues, line, n, changed, sc) {
  solveLineCalls++;
  const m = clues.length;
  // Fast path: a line with no unknowns only needs a cheap consistency check.
  let hasUnknown = false;
  for (let i = 0; i < n; i++) if (line[i] === UNKNOWN) { hasUnknown = true; break; }
  if (!hasUnknown) return lineMatches(clues, line, n);
  const stride = n + 1;
  // pref[k][i]: first k blocks fit inside cells [0, i).
  // suff[k][i]: blocks k..m-1 fit inside cells [i, n).
  const pref = sc.pref;
  const suff = sc.suff;
  // Prefix sums of "cell may be filled" for O(1) block-range checks.
  const fillOk = sc.fillOk;
  for (let i = 0; i < n; i++) fillOk[i + 1] = fillOk[i] + (line[i] !== EMPTY ? 1 : 0);

  pref[0] = 1;
  for (let i = 1; i <= n; i++) pref[i] = pref[i - 1] && line[i - 1] !== FILLED ? 1 : 0;
  for (let k = 1; k <= m; k++) {
    const base = k * stride;
    const prev = (k - 1) * stride;
    const len = clues[k - 1];
    for (let i = 1; i <= n; i++) {
      let ok = pref[base + i - 1] && line[i - 1] !== FILLED ? 1 : 0;
      if (!ok) {
        const s = i - len;
        if (s >= 0 && fillOk[i] - fillOk[s] === len) {
          if (s === 0) {
            ok = k === 1 ? 1 : 0;
          } else {
            ok = pref[prev + s - 1] && line[s - 1] !== FILLED ? 1 : 0;
          }
        }
      }
      pref[base + i] = ok;
    }
  }

  suff[m * stride + n] = 1;
  for (let i = n - 1; i >= 0; i--) {
    suff[m * stride + i] = suff[m * stride + i + 1] && line[i] !== FILLED ? 1 : 0;
  }
  for (let k = m - 1; k >= 0; k--) {
    const base = k * stride;
    const next = (k + 1) * stride;
    const len = clues[k];
    for (let i = n - 1; i >= 0; i--) {
      let ok = line[i] !== FILLED && suff[base + i + 1] ? 1 : 0;
      if (!ok) {
        const e = i + len;
        if (e <= n && fillOk[e] - fillOk[i] === len) {
          if (e === n) {
            ok = suff[next + n];
          } else {
            ok = line[e] !== FILLED && suff[next + e + 1] ? 1 : 0;
          }
        }
      }
      suff[base + i] = ok;
    }
    suff[base + n] = 0;
  }

  if (!pref[m * stride + n]) return false;

  // canEmpty[p]: some k with first k blocks before p and the rest after p.
  // canFill[p]: some block k placed at a start s covering p.
  const canEmpty = sc.canEmpty;
  const canFill = sc.canFill;
  canEmpty.fill(0, 0, n);
  canFill.fill(0, 0, n);
  for (let k = 0; k <= m; k++) {
    const pbase = k * stride;
    const sbase = k * stride;
    for (let p = 0; p < n; p++) {
      if (pref[pbase + p] && suff[sbase + p + 1]) canEmpty[p] = 1;
    }
  }
  const diff = sc.diff;
  diff.fill(0, 0, n + 1);
  for (let k = 0; k < m; k++) {
    const len = clues[k];
    const pbase = k * stride;
    const sbase = (k + 1) * stride;
    for (let s = 0; s + len <= n; s++) {
      const e = s + len;
      if (fillOk[e] - fillOk[s] !== len) continue;
      let before;
      if (s === 0) before = k === 0;
      else before = pref[pbase + s - 1] && line[s - 1] !== FILLED;
      if (!before) continue;
      let after;
      if (e === n) after = suff[sbase + n] === 1;
      else after = line[e] !== FILLED && suff[sbase + e + 1] === 1;
      if (!after) continue;
      diff[s]++;
      diff[e]--;
    }
  }
  let run = 0;
  for (let p = 0; p < n; p++) {
    run += diff[p];
    if (run > 0) canFill[p] = 1;
  }

  for (let p = 0; p < n; p++) {
    if (!canEmpty[p] && !canFill[p]) return false;
    if (line[p] === UNKNOWN) {
      if (!canEmpty[p]) {
        line[p] = FILLED;
        changed.push(p);
      } else if (!canFill[p]) {
        line[p] = EMPTY;
        changed.push(p);
      }
    } else if (line[p] === FILLED && !canFill[p]) {
      return false;
    } else if (line[p] === EMPTY && !canEmpty[p]) {
      return false;
    }
  }
  return true;
}

// Count consistent placements of a line, capped at cap+1.
export function countPlacements(clues, line, n, cap, sc) {
  const m = clues.length;
  const stride = n + 1;
  const cnt = sc.cnt;
  cnt.fill(0, 0, (m + 1) * stride);
  cnt[0] = 1;
  for (let i = 1; i <= n; i++) cnt[i] = line[i - 1] !== FILLED ? cnt[i - 1] : 0;
  const fillOk = sc.fillOk;
  for (let i = 0; i < n; i++) fillOk[i + 1] = fillOk[i] + (line[i] !== EMPTY ? 1 : 0);
  for (let k = 1; k <= m; k++) {
    const base = k * stride;
    const prev = (k - 1) * stride;
    const len = clues[k - 1];
    for (let i = 1; i <= n; i++) {
      let v = line[i - 1] !== FILLED ? cnt[base + i - 1] : 0;
      const s = i - len;
      if (s >= 0 && fillOk[i] - fillOk[s] === len) {
        let add = 0;
        if (s === 0) add = k === 1 ? 1 : 0;
        else if (line[s - 1] !== FILLED) add = cnt[prev + s - 1];
        v += add;
      }
      cnt[base + i] = v > cap ? cap + 1 : v;
    }
  }
  return cnt[m * stride + n];
}

// Per-cell placement split of a line: fillCnt[p] / emptyCnt[p] count the
// consistent placements where cell p is filled / empty (capped at 1e12).
// Uses forward/backward counting DPs; total = fillCnt[p] + emptyCnt[p] for
// every p. Counts are capped, so ratios are approximate for huge counts.
const COUNT_CAP = 1e12;
export function lineCellCounts(clues, line, n, sc) {
  const m = clues.length;
  const stride = n + 1;
  const fwd = sc.fwd;
  const bwd = sc.bwd;
  const fillOk = sc.fillOk;
  for (let i = 0; i < n; i++) fillOk[i + 1] = fillOk[i] + (line[i] !== EMPTY ? 1 : 0);
  const cap = (v) => (v > COUNT_CAP ? COUNT_CAP : v);
  fwd.fill(0, 0, (m + 1) * stride);
  fwd[0] = 1;
  for (let i = 1; i <= n; i++) fwd[i] = line[i - 1] !== FILLED ? fwd[i - 1] : 0;
  for (let k = 1; k <= m; k++) {
    const base = k * stride;
    const prev = (k - 1) * stride;
    const len = clues[k - 1];
    for (let i = 1; i <= n; i++) {
      let v = line[i - 1] !== FILLED ? fwd[base + i - 1] : 0;
      const s = i - len;
      if (s >= 0 && fillOk[i] - fillOk[s] === len) {
        let add = 0;
        if (s === 0) add = k === 1 ? 1 : 0;
        else if (line[s - 1] !== FILLED) add = fwd[prev + s - 1];
        v += add;
      }
      fwd[base + i] = cap(v);
    }
  }
  bwd.fill(0, 0, (m + 1) * stride);
  bwd[m * stride + n] = 1;
  for (let i = n - 1; i >= 0; i--) bwd[m * stride + i] = line[i] !== FILLED ? bwd[m * stride + i + 1] : 0;
  for (let k = m - 1; k >= 0; k--) {
    const base = k * stride;
    const next = (k + 1) * stride;
    const len = clues[k];
    for (let i = n - 1; i >= 0; i--) {
      let v = line[i] !== FILLED ? bwd[base + i + 1] : 0;
      const e = i + len;
      if (e <= n && fillOk[e] - fillOk[i] === len) {
        let add = 0;
        if (e === n) add = bwd[next + n];
        else if (line[e] !== FILLED) add = bwd[next + e + 1];
        v += add;
      }
      bwd[base + i] = cap(v);
    }
    bwd[base + n] = 0;
  }
  const fillCnt = sc.fillCnt;
  const emptyCnt = sc.emptyCnt;
  fillCnt.fill(0, 0, n);
  emptyCnt.fill(0, 0, n);
  for (let k = 0; k <= m; k++) {
    const fbase = k * stride;
    const bbase = k * stride;
    for (let p = 0; p < n; p++) {
      // Cell p empty means the first k blocks end before p and the rest
      // start after p; impossible when p is already known filled.
      if (line[p] !== FILLED) emptyCnt[p] = cap(emptyCnt[p] + fwd[fbase + p] * bwd[bbase + p + 1]);
    }
  }
  for (let k = 0; k < m; k++) {
    const len = clues[k];
    for (let s = 0; s + len <= n; s++) {
      const e = s + len;
      if (fillOk[e] - fillOk[s] !== len) continue;
      let before;
      if (s === 0) before = k === 0 ? 1 : 0;
      else before = line[s - 1] !== FILLED ? fwd[k * stride + s - 1] : 0;
      if (!before) continue;
      let after;
      if (e === n) after = bwd[(k + 1) * stride + n];
      else after = line[e] !== FILLED ? bwd[(k + 1) * stride + e + 1] : 0;
      if (!after) continue;
      const ways = cap(before * after);
      for (let p = s; p < e; p++) fillCnt[p] = cap(fillCnt[p] + ways);
    }
  }
  return { fill: fillCnt, empty: emptyCnt, total: fwd[m * stride + n] };
}

// Enumerate consistent placements of a line (each a Uint8Array of FILLED/EMPTY
// over the line's unknown cells; known cells are left as-is). Stops after cap.
export function enumPlacements(clues, line, n, cap, out) {
  const m = clues.length;
  const fillOk = new Uint16Array(n + 1);
  for (let i = 0; i < n; i++) fillOk[i + 1] = fillOk[i] + (line[i] !== EMPTY ? 1 : 0);
  const cur = new Uint8Array(n).fill(EMPTY);
  // Precompute, for pruning, the earliest start of each block and the latest.
  function rec(k, pos) {
    if (out.length >= cap) return;
    // The mandatory gap cell just before pos must be empty-compatible.
    if (k > 0 && line[pos - 1] === FILLED) return;
    if (k === m) {
      // Remaining cells must be empty-compatible.
      for (let i = pos; i < n; i++) if (line[i] === FILLED) return;
      out.push(cur.slice());
      return;
    }
    const len = clues[k];
    // Minimum room the remaining blocks need after this one.
    let minAfter = 0;
    for (let j = k + 1; j < m; j++) minAfter += clues[j] + 1;
    for (let s = pos; s + len + minAfter <= n; s++) {
      if (s > pos && line[s - 1] === FILLED) break; // gap cell must be emptyable
      if (s > pos) {
        // Cells between pos and s must be empty-compatible.
        let bad = false;
        for (let i = pos; i < s; i++) if (line[i] === FILLED) { bad = true; break; }
        if (bad) continue;
      }
      if (fillOk[s + len] - fillOk[s] !== len) continue;
      for (let i = s; i < s + len; i++) cur[i] = FILLED;
      const saved = cur.slice(s + len, n);
      rec(k + 1, s + len + 1);
      for (let i = s; i < s + len; i++) cur[i] = EMPTY;
      for (let i = s + len; i < n; i++) cur[i] = saved[i - (s + len)];
      if (out.length >= cap) return;
    }
  }
  rec(0, 0);
}

// ---------------------------------------------------------------------------
// Solver state: one puzzle.
// ---------------------------------------------------------------------------
export class Puzzle {
  constructor(w, h, rowClues, colClues, scratch) {
    this.w = w;
    this.h = h;
    this.rowClues = rowClues;
    this.colClues = colClues;
    this.grid = new Uint8Array(w * h); // 0 unknown, 1 filled, 2 empty
    this.lineBuf = new Uint8Array(Math.max(w, h));
    if (scratch) {
      this.scratch = scratch;
    } else {
      let maxM = 0;
      for (const cl of [...rowClues, ...colClues]) if (cl.length > maxM) maxM = cl.length;
      this.scratch = new Scratch(Math.max(w, h), maxM);
    }
  }

  rowLine(r) {
    const line = this.lineBuf.subarray(0, this.w);
    line.set(this.grid.subarray(r * this.w, r * this.w + this.w));
    return line;
  }

  colLine(c) {
    const line = this.lineBuf.subarray(0, this.h);
    for (let r = 0; r < this.h; r++) line[r] = this.grid[r * this.w + c];
    return line;
  }

  writeRow(r, line, changed) {
    for (const p of changed) this.grid[r * this.w + p] = line[p];
  }

  writeCol(c, line, changed) {
    for (const p of changed) this.grid[p * this.w + c] = line[p];
  }

  // Propagate from an initial dirty set. dirty is an array of line ids:
  // 0..h-1 rows, h..h+w-1 columns. Returns false on contradiction.
  propagate(dirty) {
    const rowDirty = new Uint8Array(this.h);
    const colDirty = new Uint8Array(this.w);
    const stack = [];
    const pushRow = (r) => { if (!rowDirty[r]) { rowDirty[r] = 1; stack.push(r); } };
    const pushCol = (c) => { if (!colDirty[c]) { colDirty[c] = 1; stack.push(this.h + c); } };
    for (const id of dirty) {
      if (id < this.h) pushRow(id);
      else pushCol(id - this.h);
    }
    const changed = [];
    while (stack.length) {
      const id = stack.pop();
      changed.length = 0;
      if (id < this.h) {
        const line = this.rowLine(id);
        rowDirty[id] = 0;
        if (!solveLine(this.rowClues[id], line, this.w, changed, this.scratch)) return false;
        this.writeRow(id, line, changed);
        for (const p of changed) pushCol(p);
      } else {
        const c = id - this.h;
        const line = this.colLine(c);
        colDirty[c] = 0;
        if (!solveLine(this.colClues[c], line, this.h, changed, this.scratch)) return false;
        this.writeCol(c, line, changed);
        for (const p of changed) pushRow(p);
      }
    }
    return true;
  }

  isComplete() {
    for (let i = 0; i < this.grid.length; i++) if (this.grid[i] === UNKNOWN) return false;
    return true;
  }

  verify() {
    for (let r = 0; r < this.h; r++) {
      if (!lineMatches(this.rowClues[r], this.grid.subarray(r * this.w, r * this.w + this.w), this.w)) return false;
    }
    const col = new Uint8Array(this.h);
    for (let c = 0; c < this.w; c++) {
      for (let r = 0; r < this.h; r++) col[r] = this.grid[r * this.w + c];
      if (!lineMatches(this.colClues[c], col, this.h)) return false;
    }
    return true;
  }

  clone() {
    const p = new Puzzle(this.w, this.h, this.rowClues, this.colClues, this.scratch);
    p.grid.set(this.grid);
    return p;
  }
}

function lineMatches(clues, line, n) {
  let k = 0;
  let i = 0;
  while (i < n) {
    if (line[i] === FILLED) {
      let len = 0;
      while (i < n && line[i] === FILLED) { len++; i++; }
      if (k >= clues.length || clues[k] !== len) return false;
      k++;
    } else {
      i++;
    }
  }
  return k === clues.length;
}

// ---------------------------------------------------------------------------
// Search: depth-first, branching on the placements of the most constrained
// line (fewest consistent placements >= 2). `budget` counts search nodes.
// ---------------------------------------------------------------------------
function search(puz, budget) {
  if (!puz.propagate(allLines(puz))) return null;
  return dfs(puz, budget, 0);
}

function allLines(puz) {
  const ids = [];
  for (let r = 0; r < puz.h; r++) ids.push(r);
  for (let c = 0; c < puz.w; c++) ids.push(puz.h + c);
  return ids;
}

// Most constrained branchable line: the line with the fewest consistent
// placements (>= 2) among all lines that still hold unknowns.
export function pickBranch(puz) {
  // Counting placements is O(blocks * length), so only the lines with the
  // fewest unknown cells are evaluated as candidates.
  const cands = [];
  for (let r = 0; r < puz.h; r++) {
    let unk = 0;
    for (let i = 0; i < puz.w; i++) if (puz.grid[r * puz.w + i] === UNKNOWN) unk++;
    if (unk) cands.push({ isRow: true, idx: r, unk });
  }
  for (let c = 0; c < puz.w; c++) {
    let unk = 0;
    for (let r = 0; r < puz.h; r++) if (puz.grid[r * puz.w + c] === UNKNOWN) unk++;
    if (unk) cands.push({ isRow: false, idx: c, unk });
  }
  cands.sort((a, b) => a.unk - b.unk);
  let best = null;
  let bestCount = Infinity;
  const colBuf = new Uint8Array(puz.h);
  const limit = Math.min(cands.length, 15);
  for (let i = 0; i < limit; i++) {
    const cd = cands[i];
    let cnt;
    if (cd.isRow) {
      cnt = countPlacements(puz.rowClues[cd.idx], puz.grid.subarray(cd.idx * puz.w, cd.idx * puz.w + puz.w), puz.w, PLACEMENT_ENUM_MAX, puz.scratch);
    } else {
      for (let r = 0; r < puz.h; r++) colBuf[r] = puz.grid[r * puz.w + cd.idx];
      cnt = countPlacements(puz.colClues[cd.idx], colBuf, puz.h, PLACEMENT_ENUM_MAX, puz.scratch);
    }
    if (cnt >= 2 && cnt < bestCount) {
      bestCount = cnt;
      best = cd;
      if (cnt === 2) break;
    }
  }
  return best === null ? null : { isRow: best.isRow, index: best.idx, count: bestCount };
}

// Order placements of the branching line by how likely they are under the
// perpendicular lines: each perpendicular line's per-cell fill/empty split
// gives an approximate probability for the branching cell, and a placement
// scores the sum of log-probabilities of its cells.
export function orderPlacements(puz, isRow, idx, placements) {
  // Ordering thousands of placements costs more than it saves (the
  // likelihood signal is weak while lines are nearly unconstrained), so
  // only order small placement sets and leave large ones in enumeration order.
  if (placements.length > 128) return;
  const n = isRow ? puz.w : puz.h;
  const perp = new Float64Array(n);
  const buf = new Uint8Array(Math.max(puz.w, puz.h));
  for (let i = 0; i < n; i++) {
    let fill;
    let empty;
    if (isRow) {
      for (let r = 0; r < puz.h; r++) buf[r] = puz.grid[r * puz.w + i];
      ({ fill, empty } = lineCellCounts(puz.colClues[i], buf, puz.h, puz.scratch));
    } else {
      ({ fill, empty } = lineCellCounts(puz.rowClues[i], puz.grid.subarray(i * puz.w, i * puz.w + puz.w), puz.w, puz.scratch));
    }
    const f = fill[idx];
    const e = empty[idx];
    perp[i] = (f + 0.5) / (f + e + 1);
  }
  const scored = placements.map((pl) => {
    let s = 0;
    for (let i = 0; i < n; i++) {
      const p = perp[i];
      s += pl[i] === FILLED ? Math.log(p) : Math.log(1 - p);
    }
    return { pl, s };
  });
  scored.sort((a, b) => b.s - a.s);
  placements.length = 0;
  for (const { pl } of scored) placements.push(pl);
}

// Most balanced unknown cell of a line: the cell whose fill/empty split is
// closest to even, so either branch prunes about half the line's placements.
function pickBalancedCell(puz, isRow, idx) {
  let line;
  let clues;
  let n;
  if (isRow) {
    line = puz.grid.subarray(idx * puz.w, idx * puz.w + puz.w);
    clues = puz.rowClues[idx];
    n = puz.w;
  } else {
    line = new Uint8Array(puz.h);
    for (let r = 0; r < puz.h; r++) line[r] = puz.grid[r * puz.w + idx];
    clues = puz.colClues[idx];
    n = puz.h;
  }
  const { fill, empty } = lineCellCounts(clues, line, n, puz.scratch);
  let bestCell = null;
  let bestMin = -1;
  for (let i = 0; i < n; i++) {
    if (line[i] !== UNKNOWN) continue;
    const m = Math.min(fill[i], empty[i]);
    if (m > bestMin) {
      bestMin = m;
      bestCell = {
        idx: isRow ? idx * puz.w + i : i * puz.w + idx,
        row: isRow ? idx : i,
        col: isRow ? i : idx,
        fillFirst: fill[i] >= empty[i],
      };
    }
  }
  return bestCell;
}

// Failed-literal probing: for each unknown cell of the most constrained
// line, try both values with propagation; when one value contradicts, the
// cell is forced to the other. Repeats until a round forces nothing.
// Returns false when the puzzle itself is contradictory. `budget.probes`
// counts trial propagations and bounds the total probing work.
export function probe(puz, budget) {
  for (let round = 0; round < 40; round++) {
    const branch = pickBranch(puz);
    if (branch === null) return true;
    const cells = [];
    if (branch.isRow) {
      for (let i = 0; i < puz.w; i++) {
        if (puz.grid[branch.index * puz.w + i] === UNKNOWN) cells.push(branch.index * puz.w + i);
      }
    } else {
      for (let r = 0; r < puz.h; r++) {
        if (puz.grid[r * puz.w + branch.index] === UNKNOWN) cells.push(r * puz.w + branch.index);
      }
    }
    let forcedAny = false;
    for (const idx of cells) {
      if (puz.grid[idx] !== UNKNOWN) continue;
      if (budget.probes <= 0 || budget.work <= 0) return true;
      const r = Math.floor(idx / puz.w);
      const c = idx % puz.w;
      budget.probes--;
      budget.work--;
      const t1 = puz.clone();
      t1.grid[idx] = FILLED;
      const okF = t1.propagate([r, puz.h + c]);
      let forced = null;
      if (!okF) {
        forced = EMPTY;
      } else {
        if (budget.probes <= 0 || budget.work <= 0) return true;
        budget.probes--;
        budget.work--;
        const t2 = puz.clone();
        t2.grid[idx] = EMPTY;
        if (!t2.propagate([r, puz.h + c])) forced = FILLED;
      }
      if (forced !== null) {
        puz.grid[idx] = forced;
        if (!puz.propagate([r, puz.h + c])) return false;
        forcedAny = true;
      }
    }
    if (!forcedAny) return true;
  }
  return true;
}

function dfs(puz, budget, depth) {
  if (puz.isComplete()) return puz.verify() ? puz : null;
  if (budget.nodes <= 0) return null;
  budget.nodes--;

  // Probe before branching: forced cells found here prune the whole subtree.
  // Probing is cheap and decisive on small puzzles; on large dense puzzles
  // it forces almost nothing, so there it runs only at the root.
  const small = Math.max(puz.w, puz.h) <= 30;
  if (budget.probes > 0 && (small || depth === 0) && !probe(puz, budget)) return null;
  if (puz.isComplete()) return puz.verify() ? puz : null;

  // Branch on the most constrained line: fewest consistent placements.
  const branch = pickBranch(puz);
  if (branch === null) return null; // stalled with no branchable line
  const best = branch.index;
  const bestIsRow = branch.isRow;
  const bestCount = branch.count;

  if (bestCount <= PLACEMENT_ENUM_MAX) {
    const placements = [];
    if (bestIsRow) {
      const row = puz.grid.subarray(best * puz.w, best * puz.w + puz.w);
      enumPlacements(puz.rowClues[best], row, puz.w, bestCount, placements);
    } else {
      const col = new Uint8Array(puz.h);
      for (let r = 0; r < puz.h; r++) col[r] = puz.grid[r * puz.w + best];
      enumPlacements(puz.colClues[best], col, puz.h, bestCount, placements);
    }
    orderPlacements(puz, bestIsRow, best, placements);
    for (const pl of placements) {
      const child = puz.clone();
      const dirty = [];
      if (bestIsRow) {
        dirty.push(best);
        for (let i = 0; i < puz.w; i++) {
          if (child.grid[best * puz.w + i] === UNKNOWN) {
            child.grid[best * puz.w + i] = pl[i];
            dirty.push(puz.h + i);
          }
        }
      } else {
        dirty.push(puz.h + best);
        for (let r = 0; r < puz.h; r++) {
          if (child.grid[r * puz.w + best] === UNKNOWN) {
            child.grid[r * puz.w + best] = pl[r];
            dirty.push(r);
          }
        }
      }
      if (budget.work <= 0) return null;
      budget.work--;
      if (!child.propagate(dirty)) continue;
      const res = dfs(child, budget, depth + 1);
      if (res) return res;
      if (budget.nodes <= 0) return null;
    }
    return null;
  }

  // Too many placements to enumerate: branch on the most balanced unknown
  // cell of that line, likelier value first.
  const cell = pickBalancedCell(puz, bestIsRow, best);
  if (cell === null) return null;
  for (const v of cell.fillFirst ? [FILLED, EMPTY] : [EMPTY, FILLED]) {
    const child = puz.clone();
    child.grid[cell.idx] = v;
    if (budget.work <= 0) return null;
    budget.work--;
    if (!child.propagate([cell.row, puz.h + cell.col])) continue;
    const res = dfs(child, budget, depth + 1);
    if (res) return res;
    if (budget.nodes <= 0) return null;
  }
  return null;
}


// ---------------------------------------------------------------------------
// Driver
// ---------------------------------------------------------------------------
function solvePuzzle(puz) {
  const budget = { nodes: nodeBudget(Math.max(puz.w, puz.h)), probes: probeBudget(Math.max(puz.w, puz.h)), work: workBudget(Math.max(puz.w, puz.h)) };
  const startNodes = budget.nodes;
  const startProbes = budget.probes;
  const startWork = budget.work;
  const solved = search(puz, budget);
  return { grid: solved ? solved.grid : puz.grid, solved: !!solved, nodesUsed: startNodes - budget.nodes, probesUsed: startProbes - budget.probes, workUsed: startWork - budget.work };
}

function main() {
  const debug = !!process.env.NONO_DEBUG;
  const ids = readdirSync(INPUT_DIR).sort();
  for (const id of ids) {
    const text = readFileSync(join(INPUT_DIR, id, 'puzzle.txt'), 'utf8');
    const { w, h, rowClues, colClues } = parsePuzzle(text);
    const puz = new Puzzle(w, h, rowClues, colClues);
    const { grid, solved, nodesUsed, probesUsed, workUsed } = solvePuzzle(puz);
    if (debug) console.error(`${id} ${w}x${h} solved=${solved} nodes=${nodesUsed} probes=${probesUsed} work=${workUsed} solveLineCalls=${solveLineCalls}`);
    const rows = [];
    for (let r = 0; r < h; r++) {
      let s = '';
      for (let c = 0; c < w; c++) s += grid[r * w + c] === FILLED ? '#' : '.';
      rows.push(s);
    }
    mkdirSync(join(OUTPUT_DIR, id), { recursive: true });
    writeFileSync(join(OUTPUT_DIR, id, 'solution.txt'), rows.join('\n') + '\n');
  }
}

// Only run as a program, not when imported by a dev test.
if (process.argv[1] && import.meta.url === 'file://' + process.argv[1]) main();
