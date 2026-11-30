-- Prove2me | Theorems.hex_76.hex_84.Thm_NRR_EMP_VariableBody_cellSet_def
-- name    : NRR.EMP.VariableBody.cellSet_def
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:29:27.78698+00:00
-- url     : https://prove2.me/theorems/76843d50-5810-5146-94d3-ee68cf086881
-- title:
--   Variable Body: cell Set def
-- statement:
--   The Variable Body construction uses the cell Set def property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/Basic.lean#L84-L90
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/Basic.lean#L84-L90

import Definitions.hex_22.hex_e9.Def_NRR_EMP_VariableBody_Phase1Interface
import Definitions.hex_24.hex_f5.Def_NRR_PowerDiagram_BodyCells
import Definitions.hex_a3.hex_b8.Def_NRR_EMP_EqualAreaWeights
import Definitions.hex_b5.hex_1c.Def_NRR_EMP_WeightSpace
import Definitions.hex_5b.hex_c0.Def_NRR_EMP_NormalizedWeightSelection
import Definitions.hex_23.hex_4e.Def_NRR_EMP_VariableBody_Basic
set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR NRR.EMP NRR.EMP.VariableBody

theorem NRR.EMP.VariableBody.cellSet_def
    {K : Geometry.ConvexBody Plane} {A : ℝ} {n : ℕ}
    (hA : 0 < A) (C : BodySpace K A)
    (s : Config n) (w : Fin n → ℝ) (i : Fin n) :
    cellSet hA C s w i =
      PowerDiagram.bodyCellSet (solidBody hA C) s.pts w i := by sorry

attribute [defeq] NRR.EMP.VariableBody.cellSet_def
