-- Prove2me | Theorems.hex_d1.hex_38.Thm_NRR_EMP_VariableBody_cellSet_subset_body
-- name    : NRR.EMP.VariableBody.cellSet_subset_body
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:29:51.005241+00:00
-- url     : https://prove2.me/theorems/d138c1b8-b8e0-5881-81d3-3159658d7307
-- title:
--   Variable Body: cell Set subset body
-- statement:
--   The Variable Body construction uses the cell Set subset body property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/Basic.lean#L100-L106
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/Basic.lean#L100-L106

import Definitions.hex_22.hex_e9.Def_NRR_EMP_VariableBody_Phase1Interface
import Definitions.hex_24.hex_f5.Def_NRR_PowerDiagram_BodyCells
import Definitions.hex_a3.hex_b8.Def_NRR_EMP_EqualAreaWeights
import Definitions.hex_b5.hex_1c.Def_NRR_EMP_WeightSpace
import Definitions.hex_5b.hex_c0.Def_NRR_EMP_NormalizedWeightSelection
import Definitions.hex_23.hex_4e.Def_NRR_EMP_VariableBody_Basic
set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR NRR.EMP NRR.EMP.VariableBody

theorem NRR.EMP.VariableBody.cellSet_subset_body
    {K : Geometry.ConvexBody Plane} {A : ℝ} {n : ℕ}
    (hA : 0 < A) (C : BodySpace K A)
    (s : Config n) (w : Fin n → ℝ) (i : Fin n) :
    cellSet hA C s w i ⊆ (C.body : Set Plane) := by sorry
