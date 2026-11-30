-- Prove2me | Theorems.hex_99.hex_94.Thm_NRR_FoxNeuwirthOrderComplex_RefinedChartCarrierCore_simplexIndex_stageIndex
-- name    : NRR.FoxNeuwirthOrderComplex.RefinedChartCarrierCore.simplexIndex_stageIndex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:10:12.511165+00:00
-- url     : https://prove2.me/theorems/99946a3a-970a-5576-9131-e7baf978e3c3
-- title:
--   Refined Chart Carrier Core: simplex Index stage Index
-- statement:
--   The arithmetic cast from a maximal-simplex index to a stage and back is the identity.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RefinedChartCarrierCore.lean#L36-L40
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RefinedChartCarrierCore.lean#L36-L40

import Definitions.hex_02.hex_f5.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffineBarycentricSubdivisionCarrier
import Definitions.hex_e5.hex_45.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagClassification
import Definitions.hex_17.hex_bb.Def_NRR_PrimePolyhedron_FoxNeuwirth_SubdivisionCharts
import Definitions.hex_c2.hex_83.Def_NRR_PrimePolyhedron_FoxNeuwirth_RefinedAffineMap
import Definitions.hex_c8.hex_20.Def_NRR_PrimePolyhedron_FoxNeuwirth_PrimeOrbitCycle
import Definitions.hex_44.hex_21.Def_NRR_PrimePolyhedron_FoxNeuwirth_RefinedChartCarrierCore
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.RefinedChartCarrierCore
open MaximalFlagCode
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.RefinedChartCarrierCore.simplexIndex_stageIndex
    (hp : Nat.Prime p) (i : Fin (p - 1 + 1)) :
    simplexIndex hp (stageIndex hp i) = i := by sorry
