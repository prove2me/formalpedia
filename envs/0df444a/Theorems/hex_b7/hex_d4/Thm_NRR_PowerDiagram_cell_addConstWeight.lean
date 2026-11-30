-- Prove2me | Theorems.hex_b7.hex_d4.Thm_NRR_PowerDiagram_cell_addConstWeight
-- name    : NRR.PowerDiagram.cell_addConstWeight
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:14:02.566707+00:00
-- url     : https://prove2.me/theorems/b7d45f89-4ad5-502e-b7f0-70afeeb9586a
-- title:
--   Power Diagram: cell add Const Weight
-- statement:
--   **Cell invariance under a constant weight shift.** Since every power distance shifts by the
--   same constant, all defining comparisons are preserved, so the power cell is unchanged.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/WeightShift.lean#L60-L65
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/WeightShift.lean#L60-L65

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_6d.hex_47.Def_NRR_PowerDiagram
import Definitions.hex_a3.hex_b8.Def_NRR_EMP_EqualAreaWeights
import Definitions.hex_ea.hex_ea.Def_NRR_EMP_WeightShift
set_option autoImplicit true
open NRR NRR.Geometry NRR.PowerDiagram
open NRR
variable {n : ℕ}
open NRR.PowerDiagram

theorem NRR.PowerDiagram.cell_addConstWeight
    (s : Fin n → Plane) (w : Fin n → ℝ) (c : ℝ) (i : Fin n) :
    cell s (EMP.addConstWeight w c) i = cell s w i := by sorry
