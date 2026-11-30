-- Prove2me | Theorems.hex_85.hex_a9.Thm_NRR_PowerDiagram_powerDist_addConstWeight
-- name    : NRR.PowerDiagram.powerDist_addConstWeight
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:13:06.972844+00:00
-- url     : https://prove2.me/theorems/85a9afe2-2edf-51a8-9840-35f41b5f282f
-- title:
--   Power Diagram: power Dist add Const Weight
-- statement:
--   **Power distance under a constant weight shift.** Adding `c` to all weights decreases every
--   power distance by exactly `c`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/WeightShift.lean#L52-L56
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/WeightShift.lean#L52-L56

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

theorem NRR.PowerDiagram.powerDist_addConstWeight
    (s : Fin n → Plane) (w : Fin n → ℝ) (c : ℝ) (i : Fin n) (x : Plane) :
    powerDist s (EMP.addConstWeight w c) i x = powerDist s w i x - c := by sorry
