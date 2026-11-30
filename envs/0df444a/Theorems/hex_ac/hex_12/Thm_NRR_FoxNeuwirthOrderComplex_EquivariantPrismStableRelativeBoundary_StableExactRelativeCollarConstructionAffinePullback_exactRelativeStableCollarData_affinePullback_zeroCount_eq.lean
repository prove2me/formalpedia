-- Prove2me | Theorems.hex_ac.hex_12.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_StableExactRelativeCollarConstructionAffinePullback_exactRelativeStableCollarData_affinePullback_zeroCount_eq
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableExactRelativeCollarConstructionAffinePullback.exactRelativeStableCollarData_affinePullback_zeroCount_eq
-- status  : Open
-- author  : @marwahaha
-- created : 2026-11-30T14:28:23.308753+00:00
-- url     : https://prove2.me/theorems/ac12b96c-6da9-5624-8e32-a3ac3483b0ed
-- title:
--   Stable Exact Relative Collar Construction Affine Pullback: exact Relative Stable Collar Data affine Pullback zero Count eq
-- statement:
--   The exact certificate identifies the two stable endpoint counts.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableExactRelativeCollarConstructionAffinePullback.lean#L193-L200
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableExactRelativeCollarConstructionAffinePullback.lean#L193-L200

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableExactRelativeCollarConstructionAffinePullback.exactRelativeStableCollarData_affinePullback_zeroCount_eq
    (hp : Nat.Prime p)
    (F₀ F₁ : ZeroFreeMap hp)
    (H : ZeroFreeHomotopy hp F₀ F₁)
    (A₀ : StableRegularApproximation hp F₀.map)
    (A₁ : StableRegularApproximation hp F₁.map) :
    A₀.zeroCount = A₁.zeroCount := by sorry
