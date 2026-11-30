-- Prove2me | Theorems.hex_bb.hex_54.Thm_NRR_FoxNeuwirth_cellularBoundary_ne_zero_iff
-- name    : NRR.FoxNeuwirth.cellularBoundary_ne_zero_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:21:39.298612+00:00
-- url     : https://prove2.me/theorems/bb548bc1-a57f-522c-9c85-7594849b38af
-- title:
--   Fox Neuwirth: cellular Boundary ne zero iff
-- statement:
--   The support of a formal cellular boundary is exactly the set of facets.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrientedBoundary.lean#L135-L138
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrientedBoundary.lean#L135-L138

import Definitions.hex_1a.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_Orientation
import Definitions.hex_95.hex_b1.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrientedBoundary
set_option autoImplicit true
open NRR
variable {p : Nat}
open NRR.FoxNeuwirth
noncomputable section

theorem NRR.FoxNeuwirth.cellularBoundary_ne_zero_iff
    (a b : BarredPermutation p) :
    cellularBoundary b a ≠ 0 ↔ a.IsFacet b := by sorry
