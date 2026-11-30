-- Prove2me | Theorems.hex_9e.hex_be.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_RouteBFacetTargetComposition_facetMatrix_witnessTarget
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RouteBFacetTargetComposition.facetMatrix_witnessTarget
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:59:29.639891+00:00
-- url     : https://prove2.me/theorems/9ebe14d0-91e4-5985-97a2-940ad32456ed
-- title:
--   Route BFacet Target Composition: facet Matrix witness Target
-- statement:
--   The facet matrix of the universal triangular target.  Both the row and the column index are
--   reindexed by `augmentedRowEquiv`, which is the dimension used inside `facetMatrix`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBFacetTargetComposition.lean#L49-L70
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBFacetTargetComposition.lean#L49-L70

import Definitions.hex_f3.hex_3e.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBEndpointFacetTargets
import Definitions.hex_c1.hex_74.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGenericityNonzero
import Definitions.hex_b6.hex_13.Def_NRR_PrimePolyhedron_FoxNeuwirth_ExplicitAffineRelativeCollarAssignmentReverse
import Definitions.hex_a7.hex_d7.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBFacetTargetComposition
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RouteBFacetTargetComposition
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollar.Polynomials
open ReferenceAffineOrbitCount
open ExplicitAffineRelativeCollar.RouteB
open ExplicitAffineRelativeCollarCompose
open ExplicitAffineRelativeCollarAssignmentCompose
open ExplicitAffineRelativeCollarReverse
open ExplicitAffineRelativeCollarAssignmentReverse
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open EquivariantPrismGenericityNonzero
open RouteBEndpointFacetTargets
open ExplicitAffineRelativeCollar.RouteB
variable {p N₀ N₁ M L : Nat}
variable (hp : Nat.Prime p)

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RouteBFacetTargetComposition.facetMatrix_witnessTarget
    (k : Fin (p + 1)) :
    facetMatrix hp (⟨facetWitnessTarget hp k⟩ : VertexMap p) k =
      fun r c => Fin.lastCases (1 : Real)
        (fun s => Fin.lastCases 0 (fun t => if s = t then 1 else 0)
          (augmentedRowEquiv hp c))
        (augmentedRowEquiv hp r) := by sorry
