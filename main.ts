// Nonogram solver: exact DP line solving to a fixed point, then depth-first
// search branching on whole-line placements (the line with the fewest
// consistent placements first). Fully deterministic: every budget is counted
// in nodes / line solves, never in wall-clock time, no randomness.
//
// Input:  /input/<id>/puzzle.txt  ("<w> <h>", row clues, then column clues;
//         an empty clue is "0"). Output: /output/<id>/solution.txt with '#'/'.'.
// Env: MAKEFUN_INPUT_DIR (default /input), MAKEFUN_OUTPUT_DIR (default /output).
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// ---------------------------------------------------------------- line DP
// solveLineDP(line, clue, out): exact intersection of every placement of the
// blocks consistent with the known cells. Returns false on contradiction.
// fwd[j][i]: blocks 0..j-1 fit inside [0, i). bwd[j][i]: blocks j..k-1 fit
// inside [i, L). Both are flat (k+1) x (L+1) Uint8 arrays held in `tmp`.
function solveLineDP(line, clue, out, tmp) {
  const L = line.length;
  const k = clue.length;
  const W = L + 1;
  const fwd = tmp.fwd;
  const bwd = tmp.bwd;
  // Prefix counts of known EMPTY / FILLED for O(1) range checks.
  const pe = tmp.pe;
  const pf = tmp.pf;
  pe[0] = 0;
  pf[0] = 0;
  for (let i = 0; i < L; i++) {
    pe[i + 1] = pe[i] + (line[i] === EMPTY ? 1 : 0);
    pf[i + 1] = pf[i] + (line[i] === FILLED ? 1 : 0);
  }
  const noEmpty = (a, b) => pe[b] - pe[a] === 0;
  const noFilled = (a, b) => pf[b] - pf[a] === 0;

  for (let i = 0; i <= L; i++) fwd[i] = noFilled(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const base = j * W;
    const prev = (j - 1) * W;
    fwd[base] = 0; // no block fits in an empty prefix
    for (let i = 1; i <= L; i++) {
      let ok = fwd[base + i - 1] === 1 && line[i - 1] !== FILLED;
      if (!ok) {
        const s = i - len;
        if (s >= 0 && noEmpty(s, i)) {
          if (j === 1) ok = fwd[s] === 1;
          else ok = s >= 1 && line[s - 1] !== FILLED && fwd[prev + s - 1] === 1;
        }
      }
      fwd[base + i] = ok ? 1 : 0;
    }
  }
  if (fwd[k * W + L] !== 1) return false;

  for (let i = 0; i <= L; i++) bwd[k * W + i] = noFilled(i, L) ? 1 : 0;
  for (let j = 0; j < k; j++) bwd[j * W + L] = 0; // blocks remain, no cells left
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    const base = j * W;
    const next = (j + 1) * W;
    for (let i = L - 1; i >= 0; i--) {
      let ok = line[i] !== FILLED && bwd[base + i + 1] === 1;
      if (!ok) {
        const e = i + len;
        if (e <= L && noEmpty(i, e)) {
          if (j === k - 1) ok = bwd[k * W + e] === 1;
          else ok = e < L && line[e] !== FILLED && bwd[next + e + 1] === 1;
        }
      }
      bwd[base + i] = ok ? 1 : 0;
    }
  }

  // canEmpty[c]: some split of the blocks around c with c left empty.
  // canFill[c]: some block placed covering c.
  for (let c = 0; c < L; c++) {
    if (line[c] === FILLED) {
      out[c] = FILLED;
      continue;
    }
    if (line[c] === EMPTY) {
      out[c] = EMPTY;
      continue;
    }
    let canE = false;
    for (let j = 0; j <= k; j++) {
      if (fwd[j * W + c] === 1 && bwd[j * W + c + 1] === 1) {
        canE = true;
        break;
      }
    }
    let canF = false;
    for (let j = 0; j < k && !canF; j++) {
      const len = clue[j];
      const sMin = c - len + 1;
      for (let s = sMin < 0 ? 0 : sMin; s <= c && s + len <= L; s++) {
        if (!noEmpty(s, s + len)) continue;
        const left =
          j === 0
            ? fwd[s] === 1
            : s >= 1 && line[s - 1] !== FILLED && fwd[j * W + s - 1] === 1;
        if (!left) continue;
        const e = s + len;
        const right =
          j === k - 1
            ? bwd[k * W + e] === 1
            : e < L && line[e] !== FILLED && bwd[(j + 1) * W + e + 1] === 1;
        if (right) {
          canF = true;
          break;
        }
      }
    }
    if (!canE && !canF) return false;
    out[c] = canF && !canE ? FILLED : !canF && canE ? EMPTY : UNKNOWN;
  }
  return true;
}

// ------------------------------------------------------- placement listing
// All full placements of `clue` on `line` consistent with its known cells,
// up to `cap + 1` of them (the +1 lets the caller tell "too many"). Each
// placement is an Int8Array of FILLED/EMPTY. Deterministic order: block
// starts ascending, left to right.
function listPlacements(line, clue, cap, scratch) {
  const L = line.length;
  const k = clue.length;
  const out = [];
  const cur = scratch; // Int8Array(L), filled with EMPTY then blocks drawn in
  cur.fill(EMPTY);
  // suffixMin[j]: cells needed from block j onward (blocks + mandatory gaps).
  const suffixMin = new Int32Array(k + 1);
  for (let j = k - 1; j >= 0; j--) {
    suffixMin[j] = suffixMin[j + 1] + clue[j] + (j + 1 < k ? 1 : 0);
  }
  // nextFilled[i]: first index >= i that is known FILLED (or L).
  const nextFilled = new Int32Array(L + 1);
  let nf = L;
  for (let i = L - 1; i >= 0; i--) {
    if (line[i] === FILLED) nf = i;
    nextFilled[i] = nf;
  }
  nextFilled[L] = L;

  const rec = (j, pos) => {
    if (out.length > cap) return;
    if (j === k) {
      // Tail must hold no known FILLED.
      if (nextFilled[pos] < L) return;
      out.push(Int8Array.from(cur));
      return;
    }
    const len = clue[j];
    const lastStart = L - suffixMin[j];
    for (let s = pos; s <= lastStart; s++) {
      // Gap [pos, s) must hold no known FILLED; block [s, s+len) no EMPTY.
      if (nextFilled[pos] < s) break; // a FILLED in the gap can never be covered
      let bad = false;
      for (let t = s; t < s + len; t++) {
        if (line[t] === EMPTY) {
          bad = true;
          break;
        }
      }
      if (bad) {
        // Block starting later may still work only if it does not skip a
        // FILLED: if line[s] is FILLED this start is impossible, and any
        // later start leaves that FILLED in the gap -> break as well when
        // the cell at s is FILLED. Otherwise keep scanning.
        if (line[s] === FILLED) break;
        continue;
      }
      // Separator after the block (unless last) must not be FILLED.
      if (j + 1 < k && line[s + len] === FILLED) {
        if (line[s] === FILLED) break;
        continue;
      }
      for (let t = s; t < s + len; t++) cur[t] = FILLED;
      rec(j + 1, s + len + (j + 1 < k ? 1 : 0));
      for (let t = s; t < s + len; t++) cur[t] = EMPTY;
      if (out.length > cap) return;
      // If this start covered a known FILLED at s, later starts cannot.
      if (line[s] === FILLED) break;
    }
  };
  rec(0, 0);
  return out;
}

// Count the placements of `clue` on `line` consistent with its known cells,
// capped at `cap + 1` (so a result of cap + 1 means "more than cap"). O(k*L),
// no enumeration. cnt is a flat (k+1) x (L+1) Int32 scratch in `tmp`.
function countPlacements(line, clue, cap, tmp) {
  const L = line.length;
  const k = clue.length;
  const W = L + 1;
  const cnt = tmp.cnt;
  const pe = tmp.pe;
  const pf = tmp.pf;
  pe[0] = 0;
  pf[0] = 0;
  for (let i = 0; i < L; i++) {
    pe[i + 1] = pe[i] + (line[i] === EMPTY ? 1 : 0);
    pf[i + 1] = pf[i] + (line[i] === FILLED ? 1 : 0);
  }
  const noEmpty = (a, b) => pe[b] - pe[a] === 0;
  const noFilled = (a, b) => pf[b] - pf[a] === 0;
  const CAP1 = cap + 1;
  for (let i = 0; i <= L; i++) cnt[i] = noFilled(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const base = j * W;
    const prev = (j - 1) * W;
    cnt[base] = 0;
    for (let i = 1; i <= L; i++) {
      let v = line[i - 1] !== FILLED ? cnt[base + i - 1] : 0;
      const s = i - len;
      if (s >= 0 && noEmpty(s, i)) {
        if (j === 1) v += cnt[s];
        else if (s >= 1 && line[s - 1] !== FILLED) v += cnt[prev + s - 1];
      }
      cnt[base + i] = v > CAP1 ? CAP1 : v;
    }
  }
  return cnt[k * W + L];
}

// ------------------------------------------------------------------ solver
class Solver {
  constructor(width, height, rows, cols) {
    this.W = width;
    this.H = height;
    this.rows = rows;
    this.cols = cols;
    this.nodes = 0;
    this.lineSolves = 0;
    this.aborted = false;
    const maxL = Math.max(width, height);
    const maxK = Math.max(
      0,
      ...rows.map((c) => c.length),
      ...cols.map((c) => c.length),
    );
    this.tmp = {
      fwd: new Uint8Array((maxK + 1) * (maxL + 1)),
      bwd: new Uint8Array((maxK + 1) * (maxL + 1)),
      pe: new Int32Array(maxL + 1),
      pf: new Int32Array(maxL + 1),
      cnt: new Int32Array((maxK + 1) * (maxL + 1)),
    };
    this.rowBuf = new Int8Array(width);
    this.rowOut = new Int8Array(width);
    this.colBuf = new Int8Array(height);
    this.colOut = new Int8Array(height);
    this.placeScratch = new Int8Array(maxL);
  }

  // Propagate DP line solving to a fixed point. Returns 'solved' | 'stuck' |
  // 'contradiction'. `grid` is modified in place. `seeds` is null (every line
  // dirty) or {rows: [...], cols: [...]} of lines to start from; only lines
  // reached from a changed cell are ever solved, which makes a trial after
  // one changed line cheap.
  propagate(grid, seeds = null) {
    const { W, H } = this;
    const rowDirty = new Uint8Array(H);
    const colDirty = new Uint8Array(W);
    if (seeds === null) {
      rowDirty.fill(1);
      colDirty.fill(1);
    } else {
      for (const y of seeds.rows) rowDirty[y] = 1;
      for (const x of seeds.cols) colDirty[x] = 1;
    }
    let changed = true;
    while (changed) {
      changed = false;
      for (let y = 0; y < H; y++) {
        if (!rowDirty[y]) continue;
        rowDirty[y] = 0;
        let unknown = 0;
        for (let x = 0; x < W; x++) {
          const v = grid[y * W + x];
          this.rowBuf[x] = v;
          if (v === UNKNOWN) unknown++;
        }
        if (unknown === 0) continue;
        if (++this.lineSolves > this.workBudget) {
          this.aborted = true;
          return 'stuck';
        }
        if (!solveLineDP(this.rowBuf, this.rows[y], this.rowOut, this.tmp)) {
          return 'contradiction';
        }
        for (let x = 0; x < W; x++) {
          if (this.rowOut[x] !== this.rowBuf[x] && this.rowOut[x] !== UNKNOWN) {
            grid[y * W + x] = this.rowOut[x];
            colDirty[x] = 1;
            changed = true;
          }
        }
      }
      for (let x = 0; x < W; x++) {
        if (!colDirty[x]) continue;
        colDirty[x] = 0;
        let unknown = 0;
        for (let y = 0; y < H; y++) {
          const v = grid[y * W + x];
          this.colBuf[y] = v;
          if (v === UNKNOWN) unknown++;
        }
        if (unknown === 0) continue;
        if (++this.lineSolves > this.workBudget) {
          this.aborted = true;
          return 'stuck';
        }
        if (!solveLineDP(this.colBuf, this.cols[x], this.colOut, this.tmp)) {
          return 'contradiction';
        }
        for (let y = 0; y < H; y++) {
          if (this.colOut[y] !== this.colBuf[y] && this.colOut[y] !== UNKNOWN) {
            grid[y * W + x] = this.colOut[y];
            rowDirty[y] = 1;
            changed = true;
          }
        }
      }
    }
    for (let i = 0; i < grid.length; i++) {
      if (grid[i] === UNKNOWN) return 'stuck';
    }
    return 'solved';
  }

  // Copy one line of the grid into `buf` (isRow: row y, else column x).
  readLine(grid, isRow, idx, buf) {
    const { W } = this;
    if (isRow) {
      for (let x = 0; x < W; x++) buf[x] = grid[idx * W + x];
    } else {
      for (let y = 0; y < this.H; y++) buf[y] = grid[y * W + idx];
    }
  }

  // Write a placement onto a line; returns the positions along the line
  // whose cells actually changed (the perpendicular lines they seed).
  writeLine(grid, isRow, idx, placement) {
    const { W } = this;
    const changed = [];
    if (isRow) {
      for (let x = 0; x < W; x++) {
        if (grid[idx * W + x] !== placement[x]) {
          grid[idx * W + x] = placement[x];
          changed.push(x);
        }
      }
    } else {
      for (let y = 0; y < this.H; y++) {
        if (grid[y * W + idx] !== placement[y]) {
          grid[y * W + idx] = placement[y];
          changed.push(y);
        }
      }
    }
    return changed;
  }

  // Choose the branching line: fewest placements (>1) among lines that still
  // have unknown cells. Placement counts come from the O(k*L) counting DP;
  // only the winning line is enumerated. A line whose count exceeds the cap
  // is never branched on: its list would be truncated and the true placement
  // might be the one cut off. Returns {isRow, idx, placements},
  // {contradiction: true}, or null when no line is exactly enumerable.
  chooseBranch(grid) {
    const { W, H } = this;
    const CAP = 512;
    let best = null;
    let bestCount = Infinity;
    const buf = new Int8Array(Math.max(W, H));
    const consider = (isRow, idx, line, clue) => {
      const n = countPlacements(line, clue, CAP, this.tmp);
      if (n === 0) return { contradiction: true };
      if (n === 1) return null; // propagate would have settled it
      if (n > CAP) return null; // truncated list: never branch on it
      if (n < bestCount) {
        bestCount = n;
        best = { isRow, idx };
      }
      return null;
    };
    for (let y = 0; y < H; y++) {
      let unknown = 0;
      for (let x = 0; x < W; x++) if (grid[y * W + x] === UNKNOWN) unknown++;
      if (unknown === 0) continue;
      this.readLine(grid, true, y, buf);
      const r = consider(true, y, buf.subarray(0, W), this.rows[y]);
      if (r) return r;
      if (bestCount === 2) break;
    }
    if (bestCount !== 2) {
      for (let x = 0; x < W; x++) {
        let unknown = 0;
        for (let y = 0; y < H; y++) if (grid[y * W + x] === UNKNOWN) unknown++;
        if (unknown === 0) continue;
        this.readLine(grid, false, x, buf);
        const r = consider(false, x, buf.subarray(0, H), this.cols[x]);
        if (r) return r;
        if (bestCount === 2) break;
      }
    }
    if (!best) return null;
    this.readLine(grid, best.isRow, best.idx, buf);
    const len = best.isRow ? W : H;
    const clue = best.isRow ? this.rows[best.idx] : this.cols[best.idx];
    const pls = listPlacements(buf.subarray(0, len), clue, CAP, this.placeScratch);
    return { isRow: best.isRow, idx: best.idx, placements: pls };
  }

  // First unknown cell of the shortest line (fallback when every line has
  // more placements than the cap).
  fallbackCell(grid) {
    const { W, H } = this;
    let best = -1;
    let bestN = Infinity;
    for (let y = 0; y < H; y++) {
      let n = 0;
      let first = -1;
      for (let x = 0; x < W; x++) {
        if (grid[y * W + x] === UNKNOWN) {
          n++;
          if (first < 0) first = y * W + x;
        }
      }
      if (n > 0 && n < bestN) {
        bestN = n;
        best = first;
      }
    }
    for (let x = 0; x < W; x++) {
      let n = 0;
      let first = -1;
      for (let y = 0; y < H; y++) {
        if (grid[y * W + x] === UNKNOWN) {
          n++;
          if (first < 0) first = y * W + x;
        }
      }
      if (n > 0 && n < bestN) {
        bestN = n;
        best = first;
      }
    }
    return best;
  }

  // Cell probing on `grid` (modified in place): line solving, then every
  // unknown cell tried both ways with propagation. A value that contradicts
  // is ruled out (the other trial's propagated grid is kept); cells both
  // trials agree on are set. Repeats until a full pass moves nothing.
  // Returns 'solved' | 'stuck' | 'contradiction'.
  probe(grid) {
    const { W, H } = this;
    let status = this.propagate(grid);
    if (status !== 'stuck') return status;
    for (let pass = 0; pass < 100; pass++) {
      let moved = false;
      for (let cell = 0; cell < grid.length; cell++) {
        if (this.aborted) return 'stuck';
        if (grid[cell] !== UNKNOWN) continue;
        const y = (cell / W) | 0;
        const x = cell % W;
        const seeds = { rows: [y], cols: [x] };
        const a = grid.slice();
        a[cell] = FILLED;
        const sa = this.propagate(a, seeds);
        if (sa === 'solved') {
          grid.set(a);
          return 'solved';
        }
        const b = grid.slice();
        b[cell] = EMPTY;
        const sb = this.propagate(b, seeds);
        if (this.aborted) return 'stuck';
        if (sb === 'solved' && sa === 'contradiction') {
          grid.set(b);
          return 'solved';
        }
        if (sa === 'contradiction' && sb === 'contradiction') {
          return 'contradiction';
        }
        if (sa === 'contradiction') {
          grid.set(b);
          moved = true;
        } else if (sb === 'contradiction') {
          grid.set(a);
          moved = true;
        } else {
          let changed = false;
          for (let i = 0; i < grid.length; i++) {
            if (grid[i] === UNKNOWN && a[i] !== UNKNOWN && a[i] === b[i]) {
              grid[i] = a[i];
              changed = true;
            }
          }
          if (changed) {
            moved = true;
            status = this.propagate(grid);
            if (status !== 'stuck') return status;
          }
        }
      }
      if (!moved) return 'stuck';
    }
    return 'stuck';
  }

  dfs(grid, seeds = null) {
    if (this.aborted) return null;
    if (++this.nodes > this.nodeBudget) {
      this.aborted = true;
      return null;
    }
    const status = this.propagate(grid, seeds);
    if (status === 'solved') return grid;
    if (status === 'contradiction' || this.aborted) return null;
    const branch = this.chooseBranch(grid);
    if (branch && branch.contradiction) return null;
    if (branch) {
      for (const pl of branch.placements) {
        const g = grid.slice();
        const changed = this.writeLine(g, branch.isRow, branch.idx, pl);
        const childSeeds = branch.isRow
          ? { rows: [], cols: changed }
          : { rows: changed, cols: [] };
        const r = this.dfs(g, childSeeds);
        if (r) return r;
        if (this.aborted) return null;
      }
      return null;
    }
    // No line enumerable within the cap: branch on a single cell.
    const cell = this.fallbackCell(grid);
    if (cell < 0) return null;
    const cy = (cell / this.W) | 0;
    const cx = cell % this.W;
    for (const v of [FILLED, EMPTY]) {
      const g = grid.slice();
      g[cell] = v;
      const r = this.dfs(g, { rows: [cy], cols: [cx] });
      if (r) return r;
      if (this.aborted) return null;
    }
    return null;
  }

  // Budgets scale with puzzle size; the work budget caps line solves and is
  // shared by probing and search, so no puzzle can eat the whole run.
  solve() {
    const n = this.W * this.H;
    this.nodeBudget = n <= 600 ? 6000 : n <= 1500 ? 20000 : 20000;
    this.workBudget = n <= 600 ? 60000 : n <= 2000 ? 200000 : 80000;
    this.nodes = 0;
    this.lineSolves = 0;
    this.aborted = false;
    const grid = new Int8Array(n);
    let status = this.propagate(grid);
    if (status === 'stuck' && !this.aborted) {
      status = this.probe(grid);
    }
    if (status === 'solved') return { grid, solved: true, aborted: false };
    if (status === 'contradiction' || this.aborted) {
      return { grid, solved: false, aborted: this.aborted };
    }
    const solved = this.dfs(grid);
    return { grid: solved ?? grid, solved: solved !== null, aborted: this.aborted };
  }
}

// -------------------------------------------------------------------- main
function parsePuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].trim().split(/\s+/).map(Number);
  const clue = (l) =>
    l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number);
  const rows = lines.slice(1, 1 + height).map(clue);
  const cols = lines.slice(1 + height, 1 + height + width).map(clue);
  return { width, height, rows, cols };
}

function gridText(width, height, grid) {
  const out = [];
  for (let y = 0; y < height; y++) {
    let row = '';
    for (let x = 0; x < width; x++) {
      row += grid[y * width + x] === FILLED ? '#' : '.';
    }
    out.push(row);
  }
  return out.join('\n') + '\n';
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const p = parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const solver = new Solver(p.width, p.height, p.rows, p.cols);
  const { grid } = solver.solve();
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), gridText(p.width, p.height, grid));
}
