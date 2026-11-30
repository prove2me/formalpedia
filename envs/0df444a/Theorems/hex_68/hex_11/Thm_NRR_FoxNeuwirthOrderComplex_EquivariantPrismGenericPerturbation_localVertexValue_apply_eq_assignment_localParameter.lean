-- Prove2me | Theorems.hex_68.hex_11.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismGenericPerturbation_localVertexValue_apply_eq_assignment_localParameter
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericPerturbation.localVertexValue_apply_eq_assignment_localParameter
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:16:24.932349+00:00
-- url     : https://prove2.me/theorems/681158ae-267b-5dea-b226-68a21ef7f28b
-- title:
--   Equivariant Prism Generic Perturbation: local Vertex Value apply eq assignment local Parameter
-- statement:
--   A local scalar coordinate is exactly the corresponding global orbit parameter.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericPerturbation.lean#L127-L132
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericPerturbation.lean#L127-L132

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericPerturbation.localVertexValue_apply_eq_assignment_localParameter
    (hp : Nat.Prime p) (N L : Nat)
    (a : Assignment hp N L) (q : PrismCell hp N L)
    (i : Fin (p + 1)) (j : Fin p) :
    localVertexValue hp N L a q i j =
      a (localParameter hp N L q i j) := by sorry

attribute [defeq] NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericPerturbation.localVertexValue_apply_eq_assignment_localParameter
