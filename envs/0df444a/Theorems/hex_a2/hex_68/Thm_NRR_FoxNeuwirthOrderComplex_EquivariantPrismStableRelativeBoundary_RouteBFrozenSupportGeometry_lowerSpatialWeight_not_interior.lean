-- Prove2me | Theorems.hex_a2.hex_68.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_RouteBFrozenSupportGeometry_lowerSpatialWeight_not_interior
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RouteBFrozenSupportGeometry.lowerSpatialWeight_not_interior
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:59:54.436674+00:00
-- url     : https://prove2.me/theorems/a268b1d7-b67a-5308-b7e7-0f1af7daf464
-- title:
--   Route BFrozen Support Geometry: lower Spatial Weight not interior
-- statement:
--   In one local subdivision cylinder, positive support at time zero together with two vanishing
--   source coordinates maps to a proper face of the coarse lower simplex.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBFrozenSupportGeometry.lean#L80-L160
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBFrozenSupportGeometry.lean#L80-L160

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RouteBFrozenSupportGeometry.lowerSpatialWeight_not_interior
    (d : Nat) (q : RelativeSubdivisionCylinderCombinatorics.Cell d)
    (w : Delta (d + 1))
    (i j : Fin (d + 2)) (hij : i ≠ j)
    (hzeros : w i = 0 ∧ w j = 0)
    (hsupport : ∀ k : Fin (d + 2), 0 < w k →
      (RelativeSubdivisionCylinderCombinatorics.vertex d q k).2.1 = 0) :
    ¬ StandardSimplex.IsInterior
      (StandardSimplex.ofDelta (RelativeSubdivisionCylinderCombinatorics.spatialPoint d q w)) := by sorry
