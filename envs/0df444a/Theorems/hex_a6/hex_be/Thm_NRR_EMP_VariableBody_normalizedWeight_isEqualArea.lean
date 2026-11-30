-- Prove2me | Theorems.hex_a6.hex_be.Thm_NRR_EMP_VariableBody_normalizedWeight_isEqualArea
-- name    : NRR.EMP.VariableBody.normalizedWeight_isEqualArea
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:30:26.959749+00:00
-- url     : https://prove2.me/theorems/a6be78f7-55d2-5831-a440-b738b239ebdb
-- title:
--   Variable Body: normalized Weight is Equal Area
-- statement:
--   The Variable Body construction uses the normalized Weight is Equal Area property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/Basic.lean#L129-L134
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/Basic.lean#L129-L134

import Definitions.hex_22.hex_e9.Def_NRR_EMP_VariableBody_Phase1Interface
import Definitions.hex_24.hex_f5.Def_NRR_PowerDiagram_BodyCells
import Definitions.hex_a3.hex_b8.Def_NRR_EMP_EqualAreaWeights
import Definitions.hex_b5.hex_1c.Def_NRR_EMP_WeightSpace
import Definitions.hex_5b.hex_c0.Def_NRR_EMP_NormalizedWeightSelection
import Definitions.hex_23.hex_4e.Def_NRR_EMP_VariableBody_Basic
import Theorems.hex_4f.hex_ca.Thm_NRR_EMP_normalizedWeight_isEqualArea

set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR NRR.EMP NRR.EMP.VariableBody

theorem NRR.EMP.VariableBody.normalizedWeight_isEqualArea
    {K : Geometry.ConvexBody Plane} {A : ℝ} {n : ℕ}
    (hA : 0 < A) (hn : 0 < n)
    (C : BodySpace K A) (s : Config n) :
    IsEqualAreaWeight hA C s (normalizedWeight hA hn C s) := by sorry
