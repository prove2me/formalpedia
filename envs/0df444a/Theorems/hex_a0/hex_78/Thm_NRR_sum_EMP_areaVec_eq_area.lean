-- Prove2me | Theorems.hex_a0.hex_78.Thm_NRR_sum_EMP_areaVec_eq_area
-- name    : NRR.sum_EMP_areaVec_eq_area
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:03:07.255373+00:00
-- url     : https://prove2.me/theorems/a078f56d-671b-5363-b561-4f837d785424
-- title:
--   NRR: sum EMP area Vec eq area
-- statement:
--   **Total mass of the equal‑area area vector.** For distinct sites (`hs`) and at least one
--   site (`[NeZero n]`), the areas of the restricted power cells sum to the body area `K.area`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/EqualAreaWeights.lean#L100-L104
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/EqualAreaWeights.lean#L100-L104

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_ca.hex_14.Def_NRR_PowerDiagram_CellAreaVector
import Definitions.hex_b5.hex_1c.Def_NRR_EMP_WeightSpace
import Definitions.hex_a3.hex_b8.Def_NRR_EMP_EqualAreaWeights
set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR
variable {n : ℕ}

theorem NRR.sum_EMP_areaVec_eq_area [NeZero n]
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane) (w : Fin n → ℝ)
    (hs : Function.Injective s) :
    ∑ i, EMP.areaVec K s w i = K.area := by sorry
