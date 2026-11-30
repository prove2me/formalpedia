-- Prove2me | Theorems.hex_70.hex_05.Thm_NRR_FoxNeuwirthOrderComplex_RefinedChartCarrierCore_vertex_eq_and_coordinate_eq_of_ne_zero
-- name    : NRR.FoxNeuwirthOrderComplex.RefinedChartCarrierCore.vertex_eq_and_coordinate_eq_of_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:11:29.814153+00:00
-- url     : https://prove2.me/theorems/7005cdb4-ee93-50ab-a45b-66db981098ef
-- title:
--   Refined Chart Carrier Core: vertex eq and coordinate eq of ne zero
-- statement:
--   A nonzero coordinate of the first chart forces the same vertex and the same coordinate in the
--   second maximal chart.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RefinedChartCarrierCore.lean#L93-L105
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RefinedChartCarrierCore.lean#L93-L105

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

theorem NRR.FoxNeuwirthOrderComplex.RefinedChartCarrierCore.vertex_eq_and_coordinate_eq_of_ne_zero
    (hp : Nat.Prime p)
    (s t : Simplex p (p - 1))
    (w v : StandardSimplex (p - 1))
    (h : s.realizationPoint w = t.realizationPoint v)
    (i : Fin (p - 1 + 1))
    (hi : w i ≠ 0) :
    t i = s i ∧ v i = w i := by sorry
