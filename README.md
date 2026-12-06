# arxiv-2102-07249

Lean 4 formalization determining the reduced effectual topological complexity of all antipodal
spheres `S^n` (`n >= 1`), resolving the conjecture in Section 5 of N. Cadavid-Aguilar,
J. Gonzalez, B. Gutierrez, and C. A. Ipanaque-Zapata, *Effectual topological complexity*,
J. Topol. Anal. 16 (2024), no. 1, 53-70 (<https://arxiv.org/abs/2102.07249>).

## Main Results

Let `Sphere n` be the unit sphere in `EuclideanSpace R (Fin (n + 1))`, let `Orbit n` be its
quotient by the antipodal relation `x = y \/ x = -y`, and let `HasPlanner n r` assert that
`Sphere n x Orbit n` admits an open cover by `r + 1` sets `U i`, each carrying a continuous
homotopy `H : U i x [0, 1] -> Sphere n` with `H (z, 0) = z.1` and `[H (z, 1)] = z.2`.

- `Arxiv210207249.hasPlanner_self_iff` (`Arxiv210207249.lean`): for every `n >= 1`,
  `HasPlanner n n <-> n = 1 \/ n = 3 \/ n = 7`.
- `Arxiv210207249.arxiv_2102_07249` (`Arxiv210207249.lean`): for every `n >= 1`,
  `IsLeast {r : Nat | HasPlanner n r} (n + if n = 1 \/ n = 3 \/ n = 7 then 0 else 1)`.

The formalization develops idempotent-matrix complex `K`-theory for compact Hausdorff spaces with
Atiyah-Bott periodicity, cyclic-tensor Adams operations `psi^2` and `psi^3`, the Adams-Atiyah Hopf
invariant one theorem, analytic odd `K`-degree via `C^1` Sard regularity, a Borsuk-Ulam lower
bound `r >= n`, a twisted bidegree obstruction ruling out `r = n` when `n` is not in `{1, 3, 7}`,
and explicit coordinate and Cayley-Dickson geodesic motion planners.

## Repository Layout

- `Arxiv210207249.lean`: complete self-contained formalization and public theorems.
- `Challenge.lean` and `Solution.lean`: standalone statement specification and solution entry
  point verified by `comparator` via `comparator.json`.
- `paper/arxiv_2102_07249.tex` and `paper/arxiv_2102_07249.pdf`: mathematical exposition.
- `formalization.yaml`: metadata formatted for the Palomar registry
  (<https://submit.palomar-registry.org/>).

## Building and Verification

Requires Lean `v4.35.0-rc2` (specified in `lean-toolchain`) and Lake:

```sh
lake exe cache get
lake build
./scripts/verify-comparator.sh
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```

All exported theorems depend only on the standard Lean axioms `propext`, `Classical.choice`, and
`Quot.sound`.

## License

Apache License 2.0 (see `LICENSE`).
