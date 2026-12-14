-- Prove2me | Theorems.hex_bd.hex_0e.Thm_Kakeya_cover_sum_bound
-- name    : Kakeya.cover_sum_bound
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T13:45:25.781709+00:00
-- url     : https://prove2.me/theorems/bd0edb7e-e085-5da6-ad87-2eba8d94e5e7
-- title:
--   cover sum bound — The multi-scale covering bound.  For every `d < 2` there is a nonzero constant `c` such
-- statement:
--   **The multi-scale covering bound.**  For every `d < 2` there is a nonzero constant `c` such
--   that *every* countable cover of a Kakeya set `E ⊆ Fin 2 → ℝ` by sets of diameter at most `1/16`
--   satisfies `∑ₙ (ediam (t n)) ^ d ≥ c`.  No boundedness of `E` is assumed: the bound is proved for
--   the whole (typically unbounded) set.
--
--   **Formalization Note** This is the `Kakeya.cover_sum_bound` component of the supplied planar Kakeya development; the formal statement retains its full source hypotheses and normalization.
-- source:
--   Supplied local Lean development `Kakeya/Cover.lean`, lines 1206–1226. Exact source bytes are recorded in the private migration manifest. Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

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
import Definitions.hex_d1.hex_e5.Def_Kakeya_Hausdorff_Defs


open scoped MeasureTheory ENNReal NNReal Topology BigOperators
open MeasureTheory Set Topology Metric Finset


/-! ### Elementary sup-norm computations in `Fin 2 → ℝ` -/

theorem Kakeya.cover_sum_bound {E : Set (Fin 2 → ℝ)}
    (hE : ∀ θ : ℝ, ∃ a : Fin 2 → ℝ, seg θ a ⊆ E) (d : ℝ) (hd0 : 0 < d) (hd2 : d < 2) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ ∀ t : ℕ → Set (Fin 2 → ℝ),
      (∀ n, Metric.ediam (t n) ≤ ENNReal.ofReal (1 / 16)) → E ⊆ ⋃ n, t n →
      c ≤ ∑' n, (Metric.ediam (t n)) ^ d := by sorry
