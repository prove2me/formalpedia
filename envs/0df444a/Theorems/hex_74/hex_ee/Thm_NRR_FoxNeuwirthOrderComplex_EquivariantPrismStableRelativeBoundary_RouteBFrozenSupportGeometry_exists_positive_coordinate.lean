-- Prove2me | Theorems.hex_74.hex_ee.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_RouteBFrozenSupportGeometry_exists_positive_coordinate
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RouteBFrozenSupportGeometry.exists_positive_coordinate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T14:00:06.053152+00:00
-- url     : https://prove2.me/theorems/74ee4742-3852-5b98-828e-18fdc51cf083
-- title:
--   Route BFrozen Support Geometry: exists positive coordinate
-- statement:
--   Every simplex weight has a positive coordinate.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBFrozenSupportGeometry.lean#L68-L76
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBFrozenSupportGeometry.lean#L68-L76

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RouteBFrozenSupportGeometry.exists_positive_coordinate (w : StandardSimplex p) :
    ∃ k : Fin (p + 1), 0 < w k := by sorry
