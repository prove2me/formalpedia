-- Prove2me | Theorems.hex_a6.hex_19.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_StableExactRelativeCollarConstructionAffinePullback_exactRelativeStableCollarConstruction_affinePullback
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableExactRelativeCollarConstructionAffinePullback.exactRelativeStableCollarConstruction_affinePullback
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T14:28:23.27433+00:00
-- url     : https://prove2.me/theorems/a6196df1-49d2-5303-b5a2-9383cf229159
-- title:
--   Stable Exact Relative Collar Construction Affine Pullback: exact Relative Stable Collar Construction affine Pullback
-- statement:
--   The exact relative stable-collar construction proposition is inhabited by the concrete
--    affine-pullback collar followed by the unconditional Route B perturbation.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableExactRelativeCollarConstructionAffinePullback.lean#L204-L207
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/StableExactRelativeCollarConstructionAffinePullback.lean#L204-L207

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.StableExactRelativeCollarConstructionAffinePullback.exactRelativeStableCollarConstruction_affinePullback :
    ExactRelativeStableCollarConstructionTheorem := by sorry
