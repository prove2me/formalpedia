-- Prove2me | Theorems.hex_6a.hex_45.Thm_QuditBH_even_matching_disjoint_inf
-- name    : QuditBH.even_matching_disjoint_inf
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:58:54.327029+00:00
-- url     : https://prove2.me/theorems/6a45b2c4-edd8-58a9-be14-16badc7b9e00
-- title:
--   Even matching disjoint inf: Universal matching disjointness for even `K = 2r >= 2` (Case 1: both edges hit `K - 1`)
-- statement:
--   Universal matching disjointness for even `K = 2r >= 2` (Case 1: both edges hit `K - 1`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuditBH.even_matching_disjoint_inf` from `src/lean/QuditBH.lean` (`ARR-2026-6Q7ZC60VX78X0BP3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Chromatic, Spectral, and Basis-Invariant Noncommutative Bohnenblust-Hille Inequalities for Qudit Systems", AIRR.SCIENCE record ARR-2026-6Q7ZC60VX78X0BP3, https://airr.science/papers/ARR-2026-6Q7ZC60VX78X0BP3/ — src/lean/QuditBH.lean#L110-L119

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH

theorem QuditBH.even_matching_disjoint_inf (r u1 u2 : Nat) (hr : 1 <= r)
    (hu1 : u1 < 2 * r - 1) (hu2 : u2 < 2 * r - 1)
    (hcol : evenEdgeColor (2 * r) u1 (2 * r - 1) = evenEdgeColor (2 * r) u2 (2 * r - 1)) :
    u1 = u2 := by sorry
