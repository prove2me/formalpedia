-- Prove2me | Theorems.hex_9a.hex_ba.Thm_NRR_PowerDiagram_areaVec_apply
-- name    : NRR.PowerDiagram.areaVec_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:53:35.250412+00:00
-- url     : https://prove2.me/theorems/9aba00c4-b596-5572-a9cc-94049a1caeff
-- title:
--   Power Diagram: area Vec apply
-- statement:
--   The `i`‑th component of `areaVec` is the restricted‑cell area.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PowerDiagram/CellAreaVector.lean#L55-L57
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PowerDiagram/CellAreaVector.lean#L55-L57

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

theorem NRR.PowerDiagram.areaVec_apply
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane) (w : Fin n → ℝ) (i : Fin n) :
    areaVec K s w i = bodyCellArea K s w i := by sorry

attribute [defeq] NRR.PowerDiagram.areaVec_apply
