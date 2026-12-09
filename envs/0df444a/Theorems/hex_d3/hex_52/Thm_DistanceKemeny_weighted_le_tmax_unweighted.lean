-- Prove2me | Theorems.hex_d3.hex_52.Thm_DistanceKemeny_weighted_le_tmax_unweighted
-- name    : DistanceKemeny.weighted_le_tmax_unweighted
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T03:09:22.575863+00:00
-- url     : https://prove2.me/theorems/d3520ed6-ed28-550c-b698-e6624b6760ee
-- title:
--   Weighted le tmax unweighted: Theorem 7: `t_max` upper comparison `sum t_u (y_u - c)^2 <= t_max * sum (y_u - c)^2`
-- statement:
--   Theorem 7: `t_max` upper comparison `sum t_u (y_u - c)^2 <= t_max * sum (y_u - c)^2`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DistanceKemeny.weighted_le_tmax_unweighted` from `src/lean/DistanceKemenyConstantCore.lean` (`ARR-2026-4G3B4T37278HWTCX`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Constant-Window Collapse of Kemeny's Constant for Distance Random Walks on Finite Metric Spaces and Graphs", AIRR.SCIENCE record ARR-2026-4G3B4T37278HWTCX, https://airr.science/papers/ARR-2026-4G3B4T37278HWTCX/ (DOI: 10.5281/zenodo.24731626) â€” src/lean/DistanceKemenyConstantCore.lean#L169-L189

import Definitions.hex_1f.hex_35.Def_DistanceKemenyConstantCore_8HWTCX

open DistanceKemeny

theorem DistanceKemeny.weighted_le_tmax_unweighted (c tmax : Int) (xs : List (Int × Int))
    (hbnd : ∀ p ∈ xs, p.1 ≤ tmax) :
    sumTShift2 c xs ≤ tmax * sumShift2 c xs := by sorry
