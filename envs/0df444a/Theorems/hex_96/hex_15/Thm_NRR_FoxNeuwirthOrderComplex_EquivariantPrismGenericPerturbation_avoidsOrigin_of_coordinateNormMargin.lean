-- Prove2me | Theorems.hex_96.hex_15.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismGenericPerturbation_avoidsOrigin_of_coordinateNormMargin
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericPerturbation.avoidsOrigin_of_coordinateNormMargin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:19:38.808546+00:00
-- url     : https://prove2.me/theorems/961506ff-f43b-53aa-a5a8-a9066f7acfed
-- title:
--   Equivariant Prism Generic Perturbation: avoids Origin of coordinate Norm Margin
-- statement:
--   A positive retained coordinate norm margin implies origin avoidance on every local affine
--   simplex.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericPerturbation.lean#L357-L368
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericPerturbation.lean#L357-L368

import Definitions.hex_c1.hex_74.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGenericityNonzero
import Definitions.hex_08.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteMultivariateGenericPerturbation
import Definitions.hex_15.hex_1d.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGenericPerturbation
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open NRR
open scoped BigOperators
open MvPolynomial Polynomial
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericPerturbation
open AffinePositiveRayBoundary
open EquivariantCoordinateHomotopy
open EquivariantPrismVertexParameters
open EquivariantPrismGenericityPolynomials
open EquivariantPrismGenericityNonzero
open SubdivisionPrismCharts
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericPerturbation.avoidsOrigin_of_coordinateNormMargin
    (hp : Nat.Prime p) (N L : Nat)
    (a : Assignment hp N L) {m : Real} (hm : 0 < m)
    (hmargin : LocalAffineCoordinateNormMargin hp N L a m)
    (q : PrismCell hp N L) :
    AffinePositiveRayBoundary.VertexMap.AvoidsOrigin (localVertexMap hp N L a q) := by sorry
