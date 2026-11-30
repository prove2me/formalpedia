-- Prove2me | Theorems.hex_74.hex_3e.Thm_NRR_FoxNeuwirthOrderComplex_RefinedChartCarrierCore_refined_innerPoint_eq_of_chart_eq
-- name    : NRR.FoxNeuwirthOrderComplex.RefinedChartCarrierCore.refined_innerPoint_eq_of_chart_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:19:42.966857+00:00
-- url     : https://prove2.me/theorems/743e105e-4f5a-5254-a5b1-f34f37f95bff
-- title:
--   Refined Chart Carrier Core: refined inner Point eq of chart eq
-- statement:
--   Equal points in two refined Fox--Neuwirth charts have equal inner standard-simplex realization
--   coordinates.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RefinedChartCarrierCore.lean#L178-L202
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RefinedChartCarrierCore.lean#L178-L202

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

theorem NRR.FoxNeuwirthOrderComplex.RefinedChartCarrierCore.refined_innerPoint_eq_of_chart_eq
    (hp : Nat.Prime p) (N : Nat)
    (q r : TopCell hp N)
    (x y : Delta (p - 1))
    (h : chart hp N q x = chart hp N r y) :
    affineCompMap (p - 1) N (maximalRefinementWord N q.2) x =
      affineCompMap (p - 1) N (maximalRefinementWord N r.2) y := by sorry
