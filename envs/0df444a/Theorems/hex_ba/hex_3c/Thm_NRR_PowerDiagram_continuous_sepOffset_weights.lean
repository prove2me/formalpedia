-- Prove2me | Theorems.hex_ba.hex_3c.Thm_NRR_PowerDiagram_continuous_sepOffset_weights
-- name    : NRR.PowerDiagram.continuous_sepOffset_weights
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:33:06.947192+00:00
-- url     : https://prove2.me/theorems/ba3cdce2-e1b1-5fd2-9c8a-c569a2e16f10
-- title:
--   Power Diagram: continuous sep Offset weights
-- statement:
--   **Offsets move continuously with the weights.** For fixed sites `s`, the whole offset
--   vector `j ↦ sepOffset s w i j` depends continuously (indeed affinely) on the weights `w`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PowerDiagram/CellAreaContinuityWeights.lean#L58-L63
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PowerDiagram/CellAreaContinuityWeights.lean#L58-L63

import Mathlib
import Definitions.hex_24.hex_f5.Def_NRR_PowerDiagram_BodyCells
import Definitions.hex_d0.hex_58.Def_NRR_PowerDiagram_CellAlgebra
import Definitions.hex_34.hex_c7.Def_NRR_Geometry_HalfspaceFiniteIntersectionAreaContinuity
import Definitions.hex_72.hex_d0.Def_NRR_PowerDiagram_CellAreaContinuityWeights
set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody MeasureTheory
open scoped RealInnerProductSpace
open NRR NRR.PowerDiagram
variable {n : ℕ}

theorem NRR.PowerDiagram.continuous_sepOffset_weights
    (s : Fin n → Plane) (i : Fin n) :
    Continuous fun w : Fin n → ℝ => fun j => sepOffset s w i j := by sorry
