-- Prove2me | Theorems.hex_4f.hex_83.Thm_NRR_FoxNeuwirthOrderComplex_RefinedChartCarrierCore_refined_active_vertex_and_coefficient_eq
-- name    : NRR.FoxNeuwirthOrderComplex.RefinedChartCarrierCore.refined_active_vertex_and_coefficient_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:19:44.296964+00:00
-- url     : https://prove2.me/theorems/4f831f12-ff9d-5cb7-a02a-d0cd4368d448
-- title:
--   Refined Chart Carrier Core: refined active vertex and coefficient eq
-- statement:
--   An active refined-chart source vertex and its coefficient are independent of the chosen
--   maximal Fox--Neuwirth chart and refinement word.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RefinedChartCarrierCore.lean#L206-L291
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RefinedChartCarrierCore.lean#L206-L291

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
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open RefinedAffineMap
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.RefinedChartCarrierCore.refined_active_vertex_and_coefficient_eq
    (hp : Nat.Prime p) (N : Nat)
    (q r : TopCell hp N)
    (x y : Delta (p - 1))
    (h : chart hp N q x = chart hp N r y)
    (i : Fin (p - 1 + 1)) (hi : 0 < x i) :
    vertex hp N q i = vertex hp N r i ∧ y i = x i := by sorry
