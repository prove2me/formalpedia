-- Prove2me | Theorems.hex_96.hex_bd.Thm_NRR_EMP_areaVec_nonneg
-- name    : NRR.EMP.areaVec_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:49:08.270262+00:00
-- url     : https://prove2.me/theorems/96bdf99e-6199-5bd6-b99f-793936b4b327
-- title:
--   EMP: area Vec nonneg
-- statement:
--   Restricted power-cell areas are nonnegative.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/EqualAreaWeightOutward.lean#L100-L104
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/EqualAreaWeightOutward.lean#L100-L104

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_59.hex_ad.Def_NRR_EMP_AreaVectorTarget
import Definitions.hex_92.hex_ef.Def_NRR_EMP_VariableBody_CompactSiteFamily
import Definitions.hex_6c.hex_f1.Def_NRR_PowerDiagram_BodyCellPartition
import Definitions.hex_ca.hex_14.Def_NRR_PowerDiagram_CellAreaVector
import Definitions.hex_74.hex_49.Def_NRR_EMP_EqualAreaWeightOutward
set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
open NRR NRR.Geometry MeasureTheory
open NRR
open NRR.EMP
variable {n : Nat}

theorem NRR.EMP.areaVec_nonneg
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane) (w : Fin n → Real)
    (i : Fin n) :
    0 ≤ EMP.areaVec K s w i := by sorry
