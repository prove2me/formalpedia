-- Prove2me | Theorems.hex_71.hex_7d.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismGenericityNonzero_genericityPolynomial_ne_zero
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityNonzero.genericityPolynomial_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:17:49.415752+00:00
-- url     : https://prove2.me/theorems/717d5362-dd79-546c-aba9-169ca5d995bf
-- title:
--   Equivariant Prism Genericity Nonzero: genericity Polynomial ne zero
-- statement:
--   Every polynomial in the combined finite prism-genericity family is nonzero.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericityNonzero.lean#L730-L739
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericityNonzero.lean#L730-L739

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityNonzero.genericityPolynomial_ne_zero
    (hp : Nat.Prime p) (N L : Nat) :
    ∀ i : GenericityIndex hp N L,
      genericityPolynomial hp N L i ≠ 0 := by sorry
