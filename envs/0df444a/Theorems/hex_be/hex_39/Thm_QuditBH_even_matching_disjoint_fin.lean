-- Prove2me | Theorems.hex_be.hex_39.Thm_QuditBH_even_matching_disjoint_fin
-- name    : QuditBH.even_matching_disjoint_fin
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:59:06.216767+00:00
-- url     : https://prove2.me/theorems/be393b09-acb3-5d88-9b11-d1dde07ab64a
-- title:
--   Even matching disjoint fin: Universal matching disjointness for even `K = 2r >= 2` (Case 3: two finite edges
-- statement:
--   Universal matching disjointness for even `K = 2r >= 2` (Case 3: two finite edges
--       sharing vertex `u` with `v1, v2 < K - 1`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuditBH.even_matching_disjoint_fin` from `src/lean/QuditBH.lean` (`ARR-2026-6Q7ZC60VX78X0BP3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Chromatic, Spectral, and Basis-Invariant Noncommutative Bohnenblust-Hille Inequalities for Qudit Systems", AIRR.SCIENCE record ARR-2026-6Q7ZC60VX78X0BP3, https://airr.science/papers/ARR-2026-6Q7ZC60VX78X0BP3/ — src/lean/QuditBH.lean#L135-L144

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH

theorem QuditBH.even_matching_disjoint_fin (r u v1 v2 : Nat)
    (hv1 : v1 < 2 * r - 1) (hv2 : v2 < 2 * r - 1)
    (hcol : evenEdgeColor (2 * r) u v1 = evenEdgeColor (2 * r) u v2) : v1 = v2 := by sorry
