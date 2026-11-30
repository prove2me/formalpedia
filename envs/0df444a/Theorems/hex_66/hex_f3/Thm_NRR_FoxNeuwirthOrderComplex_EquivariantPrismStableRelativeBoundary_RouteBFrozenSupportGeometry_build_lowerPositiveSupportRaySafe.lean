-- Prove2me | Theorems.hex_66.hex_f3.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_RouteBFrozenSupportGeometry_build_lowerPositiveSupportRaySafe
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RouteBFrozenSupportGeometry.build_lowerPositiveSupportRaySafe
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:58:15.479265+00:00
-- url     : https://prove2.me/theorems/66f39c58-89ee-5ddd-a4fe-42199c590f5b
-- title:
--   Route BFrozen Support Geometry: build lower Positive Support Ray Safe
-- statement:
--   Every iterated positive endpoint stack is lower-support safe.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBFrozenSupportGeometry.lean#L298-L337
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBFrozenSupportGeometry.lean#L298-L337

import Definitions.hex_e8.hex_04.Def_NRR_PrimePolyhedron_FoxNeuwirth_EndpointStackIteratedAffinePullback
import Definitions.hex_c9.hex_74.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBSmallGenericPerturbation
import Definitions.hex_7f.hex_04.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBFrozenSupportGeometry
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
open NRR
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RouteBFrozenSupportGeometry
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open RefinedAffineMap
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollar.Polynomials
open ExplicitAffineRelativeCollarCompose
open ExplicitAffineRelativeCollarAssignmentCompose
open ExplicitAffineRelativeCollarReverse
open ExplicitAffineRelativeCollarAssignmentReverse
open ExplicitAffineRelativeCollar.RouteB
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open CompatibleRefinedChartHomotopy
open CompatibleChartMapOneStep
open EndpointStackIteratedAffinePullback
variable {p N₀ N₁ M L : Nat}
variable (hp : Nat.Prime p)

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RouteBFrozenSupportGeometry.build_lowerPositiveSupportRaySafe
    {F : ContinuousCoordinateMap p}
    (A : StableRegularApproximation hp F) :
    ∀ k : Nat,
      LowerPositiveSupportRaySafe hp
        (positiveWitness hp A.toRegularApproximation.level k).collar.cells
        (build hp A.toRegularApproximation k).assignment
  := by sorry
