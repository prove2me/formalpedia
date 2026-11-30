-- Prove2me | Theorems.hex_7d.hex_0d.Thm_NRR_FoxNeuwirthOrderComplex_RefinedChartCarrierEquivariant_realizationPoint_prime_smul
-- name    : NRR.FoxNeuwirthOrderComplex.RefinedChartCarrierEquivariant.realizationPoint_prime_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:19:57.092318+00:00
-- url     : https://prove2.me/theorems/7d0d0cb1-1300-543b-bbb7-47d7fab99916
-- title:
--   Refined Chart Carrier Equivariant: realization Point prime smul
-- statement:
--   Relabelling a maximal simplex commutes with its realization chart.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RefinedChartCarrierEquivariant.lean#L40-L65
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RefinedChartCarrierEquivariant.lean#L40-L65

import Definitions.hex_44.hex_21.Def_NRR_PrimePolyhedron_FoxNeuwirth_RefinedChartCarrierCore
import Definitions.hex_6c.hex_1d.Def_NRR_PrimePolyhedron_FoxNeuwirth_CoordinateEquivariance
import Definitions.hex_55.hex_aa.Def_NRR_PrimePolyhedron_FoxNeuwirth_RefinedChartCarrierEquivariant
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.RefinedChartCarrierEquivariant
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open RefinedAffineMap
open RefinedChartCarrierCore
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.RefinedChartCarrierEquivariant.realizationPoint_prime_smul
    (hp : Nat.Prime p) (g : PrimeSymmetry hp)
    (s : Simplex p (p - 1)) (w : StandardSimplex (p - 1)) :
    (g • s).realizationPoint w = g • s.realizationPoint w := by sorry
