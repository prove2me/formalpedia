-- Prove2me | Theorems.hex_d9.hex_dc.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismGenericPerturbation_succAbove_omittedIndex
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericPerturbation.succAbove_omittedIndex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:16:24.31007+00:00
-- url     : https://prove2.me/theorems/d9dcaed2-f766-50a0-bb87-630b9321b62b
-- title:
--   Equivariant Prism Generic Perturbation: succ Above omitted Index
-- statement:
--   The Equivariant Prism Generic Perturbation construction uses the succ Above omitted Index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericPerturbation.lean#L177-L180
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericPerturbation.lean#L177-L180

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericPerturbation.succAbove_omittedIndex
    (i j : Fin (p + 1)) (hij : i ≠ j) :
    i.succAbove (omittedIndex i j hij) = j := by sorry
