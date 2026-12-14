-- Prove2me | Theorems.hex_b3.hex_9b.Thm_Kakeya_cover_sum_bound_core
-- name    : Kakeya.cover_sum_bound_core
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T13:44:58.780223+00:00
-- url     : https://prove2.me/theorems/b39b2622-0614-5390-8837-dc98f3706b31
-- title:
--   cover sum bound core — The multi-scale covering bound
-- statement:
--   Let $0<d<2$, $\delta>0$, and let positive weights $c_k$ for $k\ge1$ satisfy $c_k^2 2^{k(2-d)}/k=\delta^2k$ and $\sum_k c_k\le1/4$. For any Kakeya set in the `Fin 2 → ℝ` model and any countable cover by sets of diameter at most $1/16$, prove $$\delta^2 2^{-d}/130000\le\sum_n(\operatorname{ediam}t_n)^d,$$ with positivity encoded by `ENNReal.ofReal` on the left.
--
--   **Formalization Note** This is the `Kakeya.cover_sum_bound_core` component of the supplied planar Kakeya development; the formal statement retains its full source hypotheses and normalization.
-- source:
--   Supplied local Lean development `Kakeya/Cover.lean`, lines 725–1204. Exact source bytes are recorded in the private migration manifest. Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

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
import Definitions.hex_15.hex_8b.Def_Kakeya_Tube_Defs


open scoped MeasureTheory ENNReal NNReal Topology BigOperators
open MeasureTheory Set Topology Metric Finset


/-! ### Elementary sup-norm computations in `Fin 2 → ℝ` -/

theorem Kakeya.cover_sum_bound_core (d : ℝ) (hd0 : 0 < d) (hd2 : d < 2)
    (δ : ℝ) (hδpos : 0 < δ) (cw : ℕ → ℝ)
    (hcwpos : ∀ k, 1 ≤ k → 0 < cw k)
    (hcwkey : ∀ k : ℕ, 1 ≤ k → cw k ^ 2 * (2:ℝ) ^ ((k:ℝ) * (2 - d)) / k = δ ^ 2 * k)
    (hcwsum : (∑' k : ℕ, ENNReal.ofReal (cw k)) ≤ 1 / 4)
    {E : Set (Fin 2 → ℝ)} (t : ℕ → Set (Fin 2 → ℝ))
    (hE : ∀ θ : ℝ, ∃ a : Fin 2 → ℝ, seg θ a ⊆ E)
    (hEd : ∀ n, Metric.ediam (t n) ≤ ENNReal.ofReal (1 / 16)) (hcov : E ⊆ ⋃ n, t n) :
    ENNReal.ofReal (δ ^ 2 * (2:ℝ) ^ (-d) / 130000) ≤ ∑' n, (Metric.ediam (t n)) ^ d := by sorry
