-- Prove2me | Theorems.hex_6a.hex_93.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_RouteBFacetTargetComposition_frozenFacetTargets_combined
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RouteBFacetTargetComposition.frozenFacetTargets_combined
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:59:41.629336+00:00
-- url     : https://prove2.me/theorems/6a93feb2-d77d-544e-a734-616250b7ca19
-- title:
--   Route BFacet Target Composition: frozen Facet Targets combined
-- statement:
--   Lower- and upper-relative targets combine into exact frozen-relative targets.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBFacetTargetComposition.lean#L191-L236
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBFacetTargetComposition.lean#L191-L236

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RouteBFacetTargetComposition.frozenFacetTargets_combined
    {Nmid M₀ L₀ M₁ L₁ : Nat}
    (C : RelativeAffineCellSystem hp N₀ Nmid M₀ L₀)
    (D : RelativeAffineCellSystem hp Nmid N₁ M₁ L₁)
    (a : Assignment hp C) (b : Assignment hp D)
    (hseam : SeamCompatible C D (vectorValue hp C a) (vectorValue hp D b))
    (hC : LowerFacetTargets hp C a)
    (hD : UpperFacetTargets hp D b) :
    FrozenFacetTargets hp (combinedCells C D)
      (combinedAssignment C D a b hseam) := by sorry
