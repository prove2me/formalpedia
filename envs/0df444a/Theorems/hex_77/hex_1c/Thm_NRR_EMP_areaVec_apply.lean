-- Prove2me | Theorems.hex_77.hex_1c.Thm_NRR_EMP_areaVec_apply
-- name    : NRR.EMP.areaVec_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:07:56.547929+00:00
-- url     : https://prove2.me/theorems/771c166e-e368-5fd3-ac6c-a3c5d80cb6dc
-- title:
--   EMP: area Vec apply
-- statement:
--   The `i`‑th component of `EMP.areaVec` is the restricted power‑cell area.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/EqualAreaWeights.lean#L74-L76
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/EqualAreaWeights.lean#L74-L76

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_ca.hex_14.Def_NRR_PowerDiagram_CellAreaVector
import Definitions.hex_b5.hex_1c.Def_NRR_EMP_WeightSpace
import Definitions.hex_a3.hex_b8.Def_NRR_EMP_EqualAreaWeights
import Theorems.hex_9a.hex_ba.Thm_NRR_PowerDiagram_areaVec_apply
attribute [local simp] NRR.PowerDiagram.areaVec_apply


set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR
variable {n : ℕ}
open NRR.EMP

theorem NRR.EMP.areaVec_apply
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane) (w : Fin n → ℝ) (i : Fin n) :
    areaVec K s w i = NRR.PowerDiagram.areaVec K s w i := by sorry

attribute [defeq] NRR.EMP.areaVec_apply
