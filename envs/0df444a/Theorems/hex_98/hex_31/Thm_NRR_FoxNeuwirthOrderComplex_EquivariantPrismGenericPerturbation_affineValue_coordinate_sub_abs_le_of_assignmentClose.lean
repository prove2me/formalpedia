-- Prove2me | Theorems.hex_98.hex_31.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismGenericPerturbation_affineValue_coordinate_sub_abs_le_of_assignmentClose
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericPerturbation.affineValue_coordinate_sub_abs_le_of_assignmentClose
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:16:24.296406+00:00
-- url     : https://prove2.me/theorems/9831bd9c-6898-544a-b1b0-bb027a4ba051
-- title:
--   Equivariant Prism Generic Perturbation: affine Value coordinate sub abs le of assignment Close
-- statement:
--   Coordinatewise assignment closeness bounds every coordinate of every local affine value.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericPerturbation.lean#L284-L318
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericPerturbation.lean#L284-L318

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericPerturbation.affineValue_coordinate_sub_abs_le_of_assignmentClose
    (hp : Nat.Prime p) (N L : Nat)
    (a' a : Assignment hp N L) {eps : Real}
    (hclose : AssignmentClose a' a eps)
    (q : PrismCell hp N L) (w : StandardSimplex p) (j : Fin p) :
    |VertexMap.affineValue (localVertexMap hp N L a' q) w j -
      VertexMap.affineValue (localVertexMap hp N L a q) w j| ≤ eps := by sorry
