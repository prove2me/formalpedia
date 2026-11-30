-- Prove2me | Theorems.hex_78.hex_7a.Thm_NRR_FoxNeuwirthOrderComplex_RefinedChartCarrierCore_maximal_source_eq_of_realizationPoint_eq
-- name    : NRR.FoxNeuwirthOrderComplex.RefinedChartCarrierCore.maximal_source_eq_of_realizationPoint_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:11:55.156518+00:00
-- url     : https://prove2.me/theorems/787aaa19-26dd-59f2-ada5-9a6479d20d8b
-- title:
--   Refined Chart Carrier Core: maximal source eq of realization Point eq
-- statement:
--   Equality of global realization points in two maximal charts forces equality of their ranked
--   standard-simplex coordinate vectors.  Ranks where the maximal flags differ have zero coordinate in
--   both charts.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RefinedChartCarrierCore.lean#L157-L174
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RefinedChartCarrierCore.lean#L157-L174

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

theorem NRR.FoxNeuwirthOrderComplex.RefinedChartCarrierCore.maximal_source_eq_of_realizationPoint_eq
    (hp : Nat.Prime p)
    (s t : Simplex p (p - 1))
    (w v : StandardSimplex (p - 1))
    (h : s.realizationPoint w = t.realizationPoint v) :
    w = v := by sorry
