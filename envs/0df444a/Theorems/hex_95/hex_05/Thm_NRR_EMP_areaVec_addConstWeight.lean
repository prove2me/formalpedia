-- Prove2me | Theorems.hex_95.hex_05.Thm_NRR_EMP_areaVec_addConstWeight
-- name    : NRR.EMP.areaVec_addConstWeight
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:19:44.341066+00:00
-- url     : https://prove2.me/theorems/9505fdd7-8f15-5d65-a6bf-ecd7874d86f8
-- title:
--   EMP: area Vec add Const Weight
-- statement:
--   **Area‑vector invariance under a constant weight shift.** Every restricted cell is unchanged,
--   hence so is its area and the whole area vector.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/WeightShift.lean#L80-L85
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/WeightShift.lean#L80-L85

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_6d.hex_47.Def_NRR_PowerDiagram
import Definitions.hex_a3.hex_b8.Def_NRR_EMP_EqualAreaWeights
import Definitions.hex_ea.hex_ea.Def_NRR_EMP_WeightShift
set_option autoImplicit true
open NRR NRR.Geometry NRR.PowerDiagram
open NRR
variable {n : ℕ}
open NRR.EMP

theorem NRR.EMP.areaVec_addConstWeight
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane) (w : Fin n → ℝ) (c : ℝ) :
    EMP.areaVec K s (EMP.addConstWeight w c) = EMP.areaVec K s w := by sorry
