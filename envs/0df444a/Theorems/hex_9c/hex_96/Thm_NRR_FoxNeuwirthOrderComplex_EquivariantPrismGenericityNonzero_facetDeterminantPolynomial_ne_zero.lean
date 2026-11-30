-- Prove2me | Theorems.hex_9c.hex_96.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismGenericityNonzero_facetDeterminantPolynomial_ne_zero
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityNonzero.facetDeterminantPolynomial_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:19:10.062082+00:00
-- url     : https://prove2.me/theorems/9c96baf1-1681-57d0-ac70-eba204cc0251
-- title:
--   Equivariant Prism Genericity Nonzero: facet Determinant Polynomial ne zero
-- statement:
--   Every facet determinant polynomial is nonzero.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericityNonzero.lean#L706-L715
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericityNonzero.lean#L706-L715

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityNonzero.facetDeterminantPolynomial_ne_zero
    (hp : Nat.Prime p) (N L : Nat)
    (q : PrismCell hp N L) (k : Fin (p + 1)) :
    facetDeterminantPolynomial hp N L q k ≠ 0 := by sorry
