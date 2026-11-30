-- Prove2me | Theorems.hex_82.hex_ba.Thm_NRR_EMP_VariableBody_areaVec_apply
-- name    : NRR.EMP.VariableBody.areaVec_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:32:08.671174+00:00
-- url     : https://prove2.me/theorems/82bab4fb-fece-5d76-bc11-aed0721c1064
-- title:
--   Variable Body: area Vec apply
-- statement:
--   The Variable Body construction uses the area Vec apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/AreaVector.lean#L39-L43
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/AreaVector.lean#L39-L43

import Mathlib
import Definitions.hex_23.hex_4e.Def_NRR_EMP_VariableBody_Basic
import Definitions.hex_c8.hex_94.Def_NRR_EMP_VariableBody_CellAreaContinuity
import Definitions.hex_fb.hex_f3.Def_NRR_EMP_VariableBody_AreaVector
import Theorems.hex_77.hex_1c.Thm_NRR_EMP_areaVec_apply
import Theorems.hex_9a.hex_ba.Thm_NRR_PowerDiagram_areaVec_apply
attribute [local simp] NRR.EMP.areaVec_apply
attribute [local simp] NRR.PowerDiagram.areaVec_apply


set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR NRR.EMP NRR.EMP.VariableBody
variable {K : Geometry.ConvexBody Plane} {A : ℝ} {n : ℕ}

theorem NRR.EMP.VariableBody.areaVec_apply
    (hA : 0 < A) (C : BodySpace K A)
    (s : Config n) (w : Fin n → ℝ) (i : Fin n) :
    areaVec hA C s w i = cellArea hA C s w i := by sorry

attribute [defeq] NRR.EMP.VariableBody.areaVec_apply
