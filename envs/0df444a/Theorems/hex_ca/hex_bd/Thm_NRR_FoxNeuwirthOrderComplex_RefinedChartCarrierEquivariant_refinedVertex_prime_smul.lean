-- Prove2me | Theorems.hex_ca.hex_bd.Thm_NRR_FoxNeuwirthOrderComplex_RefinedChartCarrierEquivariant_refinedVertex_prime_smul
-- name    : NRR.FoxNeuwirthOrderComplex.RefinedChartCarrierEquivariant.refinedVertex_prime_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:20:00.356342+00:00
-- url     : https://prove2.me/theorems/cabd4554-0216-57d0-acf1-b9520b8b85b6
-- title:
--   Refined Chart Carrier Equivariant: refined Vertex prime smul
-- statement:
--   Prime relabelling commutes with every represented refined vertex.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RefinedChartCarrierEquivariant.lean#L82-L90
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RefinedChartCarrierEquivariant.lean#L82-L90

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

theorem NRR.FoxNeuwirthOrderComplex.RefinedChartCarrierEquivariant.refinedVertex_prime_smul
    (hp : Nat.Prime p) (g : PrimeSymmetry hp)
    (s : Simplex p (p - 1)) (N : Nat) (rho : RefinementWord p N)
    (i : Fin p) :
    (g • s).refinedVertex N rho i = g • s.refinedVertex N rho i := by sorry
