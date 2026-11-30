-- Prove2me | Theorems.hex_6b.hex_b5.Thm_NRR_PowerDiagram_sum_areaVec_eq_area
-- name    : NRR.PowerDiagram.sum_areaVec_eq_area
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:57:22.553186+00:00
-- url     : https://prove2.me/theorems/6bb55be7-2f18-5ca3-a9a2-63711e213993
-- title:
--   Power Diagram: sum area Vec eq area
-- statement:
--   **Total mass of the area vector.** For distinct sites (`hs`) and at least one site
--   (`[NeZero n]`), the areas of the restricted power cells sum to the body area `K.area`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PowerDiagram/CellAreaVector.lean#L70-L87
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PowerDiagram/CellAreaVector.lean#L70-L87

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_24.hex_f5.Def_NRR_PowerDiagram_BodyCells
import Definitions.hex_6c.hex_f1.Def_NRR_PowerDiagram_BodyCellPartition
import Definitions.hex_72.hex_d0.Def_NRR_PowerDiagram_CellAreaContinuityWeights
import Definitions.hex_ca.hex_14.Def_NRR_PowerDiagram_CellAreaVector
set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody MeasureTheory
open NRR NRR.PowerDiagram
variable {n : ℕ}

theorem NRR.PowerDiagram.sum_areaVec_eq_area [NeZero n]
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane) (w : Fin n → ℝ)
    (hs : Function.Injective s) :
    ∑ i, areaVec K s w i = K.area := by sorry
