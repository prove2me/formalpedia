-- Prove2me | Theorems.hex_52.hex_51.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_StableExactRelativeCollarConstructionAffinePullback_exactRelativeStableCollarData_affinePullback_horizontalVertexFixed
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableExactRelativeCollarConstructionAffinePullback.exactRelativeStableCollarData_affinePullback_horizontalVertexFixed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T14:28:22.014153+00:00
-- url     : https://prove2.me/theorems/52515ea7-906b-528d-82c5-9c60cd33d6ec
-- title:
--   Stable Exact Relative Collar Construction Affine Pullback: exact Relative Stable Collar Data affine Pullback horizontal Vertex Fixed
-- statement:
--   The exact certificate retains the endpoint assignments literally.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableExactRelativeCollarConstructionAffinePullback.lean#L170-L179
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableExactRelativeCollarConstructionAffinePullback.lean#L170-L179

import Definitions.hex_90.hex_65.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableFullCollarRouteBInstantiation
import Definitions.hex_22.hex_b2.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableCollarRelativeSubdivisionExact
import Definitions.hex_aa.hex_e0.Def_NRR_PrimePolyhedron_FoxNeuwirth_StableExactRelativeCollarConstructionAffinePullback
set_option autoImplicit true
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableExactRelativeCollarConstructionAffinePullback
open EquivariantCoordinateHomotopy
open RefinedAffineMap
open ExplicitAffineRelativeCollar
open ExplicitAffineRelativeCollar.Parameters
open ExplicitAffineRelativeCollar.Polynomials
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open ExplicitAffineRelativeCollar.RouteB
open StableFullCollarRouteB
open StableFullCollarRouteBComplete
open StableFullCollarRouteBInstantiation
open StableCollarRelativeSubdivisionExact
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableExactRelativeCollarConstructionAffinePullback.exactRelativeStableCollarData_affinePullback_horizontalVertexFixed
    (hp : Nat.Prime p)
    (F₀ F₁ : ZeroFreeMap hp)
    (H : ZeroFreeHomotopy hp F₀ F₁)
    (A₀ : StableRegularApproximation hp F₀.map)
    (A₁ : StableRegularApproximation hp F₁.map) :
    HorizontalVertexFixed hp A₀ A₁
      (exactRelativeStableCollarData_affinePullback hp F₀ F₁ H A₀ A₁).collar
      (exactRelativeStableCollarData_affinePullback hp F₀ F₁ H A₀ A₁).assignment := by sorry
