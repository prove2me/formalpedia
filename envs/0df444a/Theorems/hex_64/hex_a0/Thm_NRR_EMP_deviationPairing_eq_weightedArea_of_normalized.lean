-- Prove2me | Theorems.hex_64.hex_a0.Thm_NRR_EMP_deviationPairing_eq_weightedArea_of_normalized
-- name    : NRR.EMP.deviationPairing_eq_weightedArea_of_normalized
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:49:08.26694+00:00
-- url     : https://prove2.me/theorems/64a03ce9-ae5b-587d-b56f-d36380f7fa78
-- title:
--   EMP: deviation Pairing eq weighted Area of normalized
-- statement:
--   For normalized weights, the target part of the pairing vanishes.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/EqualAreaWeightOutward.lean#L112-L123
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/EqualAreaWeightOutward.lean#L112-L123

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

theorem NRR.EMP.deviationPairing_eq_weightedArea_of_normalized
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane) (w : Fin n → Real)
    (hw : EMP.WeightNormalized w) :
    deviationPairing K s w = ∑ i, w i * EMP.areaVec K s w i := by sorry
