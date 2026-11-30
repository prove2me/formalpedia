-- Prove2me | Theorems.hex_77.hex_ef.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismGenericityNonzero_codimTwoMinorPolynomial_ne_zero
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityNonzero.codimTwoMinorPolynomial_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:19:11.821019+00:00
-- url     : https://prove2.me/theorems/77ef871c-9b3c-5ff8-af4f-734fddc1cc06
-- title:
--   Equivariant Prism Genericity Nonzero: codim Two Minor Polynomial ne zero
-- statement:
--   Every codimension-two minor polynomial is nonzero.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericityNonzero.lean#L718-L727
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericityNonzero.lean#L718-L727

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityNonzero.codimTwoMinorPolynomial_ne_zero
    (hp : Nat.Prime p) (N L : Nat)
    (q : PrismCell hp N L) (f : CodimTwoFace p) :
    codimTwoMinorPolynomial hp N L q f ≠ 0 := by sorry
