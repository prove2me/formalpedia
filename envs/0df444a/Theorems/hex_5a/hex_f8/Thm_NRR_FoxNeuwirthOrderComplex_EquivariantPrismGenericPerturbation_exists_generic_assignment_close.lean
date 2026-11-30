-- Prove2me | Theorems.hex_5a.hex_f8.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismGenericPerturbation_exists_generic_assignment_close
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericPerturbation.exists_generic_assignment_close
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:16:33.486117+00:00
-- url     : https://prove2.me/theorems/5af81889-891b-5fcb-bb03-834f966fddc6
-- title:
--   Equivariant Prism Generic Perturbation: exists generic assignment close
-- statement:
--   A finite family of nonzero multivariate polynomials admits a simultaneously nonvanishing
--   assignment which is genuinely pointwise close to any prescribed base assignment.
--
--   The first application of `exists_small_positive_generic` supplies a generic assignment.  A second,
--   univariate root-avoidance step moves an arbitrarily small positive distance from the base assignment
--   toward that generic point.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericPerturbation.lean#L64-L123
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericPerturbation.lean#L64-L123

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericPerturbation.exists_generic_assignment_close
    {J I : Type*} [Fintype J] [Fintype I]
    (P : I → MvPolynomial J Real) (hP : ∀ i, P i ≠ 0)
    (a : J → Real) {eps : Real} (heps : 0 < eps) :
    ∃ a' : J → Real,
      AssignmentClose a' a eps ∧
        ∀ i, MvPolynomial.eval a' (P i) ≠ 0 := by sorry
