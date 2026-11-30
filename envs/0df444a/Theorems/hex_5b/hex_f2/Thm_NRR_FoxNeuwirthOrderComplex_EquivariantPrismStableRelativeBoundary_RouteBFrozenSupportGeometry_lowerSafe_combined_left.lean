-- Prove2me | Theorems.hex_5b.hex_f2.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_RouteBFrozenSupportGeometry_lowerSafe_combined_left
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RouteBFrozenSupportGeometry.lowerSafe_combined_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:58:15.338897+00:00
-- url     : https://prove2.me/theorems/5bf2c5d7-7742-5579-beea-5b9e14f0024c
-- title:
--   Route BFrozen Support Geometry: lower Safe combined left
-- statement:
--   Lower safety is inherited by a composition from its left component.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBFrozenSupportGeometry.lean#L206-L232
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBFrozenSupportGeometry.lean#L206-L232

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.RouteBFrozenSupportGeometry.lowerSafe_combined_left
    {Nmid M₀ L₀ M₁ L₁ : Nat}
    (C : RelativeAffineCellSystem hp N₀ Nmid M₀ L₀)
    (D : RelativeAffineCellSystem hp Nmid N₁ M₁ L₁)
    (a : Assignment hp C) (b : Assignment hp D)
    (hseam : SeamCompatible C D (vectorValue hp C a) (vectorValue hp D b))
    (hC : LowerPositiveSupportRaySafe hp C a) :
    LowerPositiveSupportRaySafe hp (combinedCells C D)
      (combinedAssignment C D a b hseam) := by sorry
