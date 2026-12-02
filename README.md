# Nonogram solver

A deterministic nonogram solver (Node 22, standard library only, no
dependencies). It reads `/input/<id>/puzzle.txt` for every instance and
writes `/output/<id>/solution.txt` (`#` filled, `.` empty, one line per row).
`MAKEFUN_INPUT_DIR` / `MAKEFUN_OUTPUT_DIR` override the directories, as in
the starter.

## Algorithm

1. **Exact line solving.** Each row/column is solved exactly with a
   forward/backward dynamic program over its block clues: the intersection
   of all placements consistent with the known cells is applied, and the
   lines are propagated to a fixed point (dirty-line worklist, so a trial
   that changes one line only re-solves the lines it touches).
2. **Cell probing.** Every unknown cell is tried both ways with propagation.
   A value that contradicts is ruled out (keeping the other trial's
   propagated consequences); cells both trials agree on are set. This
   closes the medium puzzles that line solving alone leaves open.
3. **Depth-first search.** Branching is on the whole line with the fewest
   exactly-counted placements (placement counts come from a counting DP, so
   only the winning line is enumerated; a line whose placements exceed the
   cap is never branched on, since its list would be truncated). If no line
   is enumerable, it falls back to branching on a single cell of the
   shortest line.

## Determinism and budgets

All budgets are counted in work, never in wall-clock time: a node budget
and a line-solve budget per puzzle, scaled by puzzle size. The program
reads no clock, no randomness, and no files outside `/bot`, `/input`,
`/output`, `/tmp`. Two runs on the same set are byte-identical.

## Practice result (kit practice set)

- i001–i006 solved (1000 points each), i007–i010 unanswered by the search
  within budget (validly formatted, 0 points): **600,000 / 1,000,000**.
- The 60–70-side instances of this generator are random Bernoulli grids at
  ~50% density whose line solving determines almost nothing; cell probing
  does not bite on them either, and they resisted line-placement search,
  marginal-guided search, decimation, and simulated annealing in local
  testing. The solver still attempts them within a bounded budget so the
  whole run stays far inside the 60 s wall budget.

## License

MIT (see LICENSE).
