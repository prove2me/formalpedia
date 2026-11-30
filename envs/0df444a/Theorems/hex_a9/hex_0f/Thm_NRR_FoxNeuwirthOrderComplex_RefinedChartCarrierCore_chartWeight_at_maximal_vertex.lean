-- Prove2me | Theorems.hex_a9.hex_0f.Thm_NRR_FoxNeuwirthOrderComplex_RefinedChartCarrierCore_chartWeight_at_maximal_vertex
-- name    : NRR.FoxNeuwirthOrderComplex.RefinedChartCarrierCore.chartWeight_at_maximal_vertex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:19:42.541294+00:00
-- url     : https://prove2.me/theorems/a90fe237-4aaf-5bfc-a4d5-7452c9038198
-- title:
--   Refined Chart Carrier Core: chart Weight at maximal vertex
-- statement:
--   In a second maximal chart, the coordinate of a vertex of the first chart is either the
--   coordinate at the same rank or zero.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RefinedChartCarrierCore.lean#L63-L75
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RefinedChartCarrierCore.lean#L63-L75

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

theorem NRR.FoxNeuwirthOrderComplex.RefinedChartCarrierCore.chartWeight_at_maximal_vertex
    (hp : Nat.Prime p)
    (s t : Simplex p (p - 1))
    (w : StandardSimplex (p - 1))
    (i : Fin (p - 1 + 1)) :
    t.chartWeight w (s i) = if t i = s i then w i else 0 := by sorry
