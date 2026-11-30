-- Prove2me | Theorems.hex_94.hex_78.Thm_NRR_EMP_VariableBody_normalizedWeight_unique
-- name    : NRR.EMP.VariableBody.normalizedWeight_unique
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:31:57.222578+00:00
-- url     : https://prove2.me/theorems/94787910-a266-5acd-b7b6-865fc1c5fad0
-- title:
--   Variable Body: normalized Weight unique
-- statement:
--   The Variable Body construction uses the normalized Weight unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/Basic.lean#L143-L150
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/Basic.lean#L143-L150

import Definitions.hex_22.hex_e9.Def_NRR_EMP_VariableBody_Phase1Interface
import Definitions.hex_24.hex_f5.Def_NRR_PowerDiagram_BodyCells
import Definitions.hex_a3.hex_b8.Def_NRR_EMP_EqualAreaWeights
import Definitions.hex_b5.hex_1c.Def_NRR_EMP_WeightSpace
import Definitions.hex_5b.hex_c0.Def_NRR_EMP_NormalizedWeightSelection
import Definitions.hex_23.hex_4e.Def_NRR_EMP_VariableBody_Basic
import Theorems.hex_d2.hex_5d.Thm_NRR_EMP_normalizedWeight_unique

set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR NRR.EMP NRR.EMP.VariableBody

theorem NRR.EMP.VariableBody.normalizedWeight_unique
    {K : Geometry.ConvexBody Plane} {A : ℝ} {n : ℕ}
    (hA : 0 < A) (hn : 0 < n)
    (C : BodySpace K A) (s : Config n)
    {w : Fin n → ℝ}
    (hw : IsNormalizedEqualAreaWeight hA C s w) :
    w = normalizedWeight hA hn C s := by sorry
