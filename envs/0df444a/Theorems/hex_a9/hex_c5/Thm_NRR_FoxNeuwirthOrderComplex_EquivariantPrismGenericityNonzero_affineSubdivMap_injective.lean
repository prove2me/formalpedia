-- Prove2me | Theorems.hex_a9.hex_c5.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismGenericityNonzero_affineSubdivMap_injective
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityNonzero.affineSubdivMap_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:18:32.414789+00:00
-- url     : https://prove2.me/theorems/a9c5ef8b-5371-518e-bbf2-ecc37d8ccd72
-- title:
--   Equivariant Prism Genericity Nonzero: affine Subdiv Map injective
-- statement:
--   One barycentric-subdivision affine map is injective.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericityNonzero.lean#L49-L76
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericityNonzero.lean#L49-L76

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericityNonzero.affineSubdivMap_injective
    (n : Nat) (pi : Equiv.Perm (Fin (n + 1))) :
    Function.Injective (affineSubdivMap n pi) := by sorry
