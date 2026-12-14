-- Prove2me | Theorems.hex_50.hex_9e.Thm_Kakeya_exists_arc
-- name    : Kakeya.exists_arc
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T13:38:32.056117+00:00
-- url     : https://prove2.me/theorems/509e4d00-1ea6-5012-9500-29374c71b086
-- title:
--   exists arc — exists arc
-- statement:
--   For every positive natural $N$ and every real $s\in[0,1)$, construct $i<N$ such that $i/N\le s<(i+1)/N$. This specifies the standard interval containing $s$ in the regular $N$-gon subdivision.
--
--   **Formalization Note** This is the `Kakeya.exists_arc` component of the supplied planar Kakeya development; the formal statement retains its full source hypotheses and normalization.
-- source:
--   Supplied local Lean development `Kakeya/Cover.lean`, lines 312–327. Exact source bytes are recorded in the private migration manifest. Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

/-
Kakeya/Cover.lean

The multi-scale covering argument (the Córdoba route to the planar Kakeya theorem).

The main results of this file are

* `volume_biUnion_closedBall_image_le` and `volume_cthickening_image_le` — a subset of a segment of
  `1`-dimensional length `λ` has an `r`-neighbourhood of area at least `2 r λ`; this converts the
  one-dimensional covering of a Kakeya segment into a lower bound for the area of its intersection
  with a tube;
* `cover_setup` — the scale decomposition of an arbitrary small-diameter countable cover, the
  disjoint refinement into threshold layers `Hs k`, and the one-dimensional coverage inequality
  `3/4 ≤ ∑ k, lam k θ`;
* `cover_sum_bound_core` — the multi-scale counting bound, assembling the discrete operator bound
  of `Kakeya.Operator` with the direction-circle pigeonhole;
* `cover_sum_bound` — the resulting statement consumed by `Kakeya.Hausdorff`: for every `d < 2`
  there is `c ≠ 0` with `∑ₙ (ediam (t n)) ^ d ≥ c` for *every* countable cover `t` of a Kakeya set
  by sets of diameter at most `1/16`.

The final assembly into `dimH E = 2` is in `Kakeya.Main`.
-/

import Mathlib


open scoped MeasureTheory ENNReal NNReal Topology BigOperators
open MeasureTheory Set Topology Metric Finset


/-! ### Elementary sup-norm computations in `Fin 2 → ℝ` -/

lemma Kakeya.exists_arc (N : ℕ) (hN : 0 < N) (s : ℝ) (hs : s ∈ Set.Ico (0:ℝ) 1) :
    ∃ i : Fin N, s ∈ Set.Ico ((i:ℝ)/N) (((i:ℝ)+1)/N) := by sorry
