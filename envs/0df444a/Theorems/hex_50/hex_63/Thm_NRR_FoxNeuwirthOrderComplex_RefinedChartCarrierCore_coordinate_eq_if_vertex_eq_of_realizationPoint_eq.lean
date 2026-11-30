-- Prove2me | Theorems.hex_50.hex_63.Thm_NRR_FoxNeuwirthOrderComplex_RefinedChartCarrierCore_coordinate_eq_if_vertex_eq_of_realizationPoint_eq
-- name    : NRR.FoxNeuwirthOrderComplex.RefinedChartCarrierCore.coordinate_eq_if_vertex_eq_of_realizationPoint_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:11:27.43687+00:00
-- url     : https://prove2.me/theorems/5063e048-5cd4-5e5f-98f7-08c613eeae14
-- title:
--   Refined Chart Carrier Core: coordinate eq if vertex eq of realization Point eq
-- statement:
--   Equality of maximal-chart realization points gives the exact coordinate relation at each
--   ranked vertex.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RefinedChartCarrierCore.lean#L79-L89
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RefinedChartCarrierCore.lean#L79-L89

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

theorem NRR.FoxNeuwirthOrderComplex.RefinedChartCarrierCore.coordinate_eq_if_vertex_eq_of_realizationPoint_eq
    (hp : Nat.Prime p)
    (s t : Simplex p (p - 1))
    (w v : StandardSimplex (p - 1))
    (h : s.realizationPoint w = t.realizationPoint v)
    (i : Fin (p - 1 + 1)) :
    w i = if t i = s i then v i else 0 := by sorry
