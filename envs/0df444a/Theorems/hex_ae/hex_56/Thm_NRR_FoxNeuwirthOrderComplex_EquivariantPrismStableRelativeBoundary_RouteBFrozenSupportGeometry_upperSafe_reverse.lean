-- Prove2me | Theorems.hex_ae.hex_56.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_RouteBFrozenSupportGeometry_upperSafe_reverse
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RouteBFrozenSupportGeometry.upperSafe_reverse
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T14:00:09.090599+00:00
-- url     : https://prove2.me/theorems/ae56f79f-d47d-5a7b-920f-6cb0687e3f74
-- title:
--   Route BFrozen Support Geometry: upper Safe reverse
-- statement:
--   Reversal converts lower-support safety into upper-support safety.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBFrozenSupportGeometry.lean#L235-L248
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBFrozenSupportGeometry.lean#L235-L248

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RouteBFrozenSupportGeometry.upperSafe_reverse
    (C : RelativeAffineCellSystem hp N₀ N₁ M L)
    (a : Assignment hp C)
    (hC : LowerPositiveSupportRaySafe hp C a) :
    UpperPositiveSupportRaySafe hp (reverseCells C) (reverseAssignment C a) := by sorry
