-- Prove2me | Theorems.hex_89.hex_92.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismGenericityNonzero_affineCompMap_injective
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityNonzero.affineCompMap_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:16:54.271985+00:00
-- url     : https://prove2.me/theorems/89926c38-6df8-55da-bedc-9dbd2a47579b
-- title:
--   Equivariant Prism Genericity Nonzero: affine Comp Map injective
-- statement:
--   Every iterated barycentric-subdivision affine composite is injective.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericityNonzero.lean#L79-L91
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericityNonzero.lean#L79-L91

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityNonzero.affineCompMap_injective
    (n N : Nat) (rho : Fin N → Equiv.Perm (Fin (n + 1))) :
    Function.Injective (affineCompMap n N rho) := by sorry
