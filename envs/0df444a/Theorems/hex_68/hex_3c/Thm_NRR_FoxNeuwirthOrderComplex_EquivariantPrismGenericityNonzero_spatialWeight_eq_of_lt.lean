-- Prove2me | Theorems.hex_68.hex_3c.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismGenericityNonzero_spatialWeight_eq_of_lt
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityNonzero.spatialWeight_eq_of_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:18:35.351131+00:00
-- url     : https://prove2.me/theorems/683c30d6-b826-50a4-b4d1-76acd47c60cb
-- title:
--   Equivariant Prism Genericity Nonzero: spatial Weight eq of lt
-- statement:
--   Spatial weights away from the doubled staircase vertex recover a unique domain coordinate.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericityNonzero.lean#L134-L157
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericityNonzero.lean#L134-L157

import Definitions.hex_76.hex_30.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGenericityPolynomials
import Definitions.hex_a9.hex_3d.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffineSubdivisionDeterminant
import Definitions.hex_c1.hex_74.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGenericityNonzero
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
open scoped BigOperators
open MvPolynomial
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityNonzero
open EquivariantPrismVertexParameters
open EquivariantPrismGenericityPolynomials
open SubdivisionPrismCharts
open AffinePositiveRayBoundary
open ReferenceAffineOrbitCount
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityNonzero.spatialWeight_eq_of_lt
    (hp : Nat.Prime p) (k : Fin p) (w : StandardSimplex p)
    (i : Fin p) (hi : i.1 < k.1) :
    spatialWeight hp k w (spatialIndex hp i) = w i.castSucc := by sorry
