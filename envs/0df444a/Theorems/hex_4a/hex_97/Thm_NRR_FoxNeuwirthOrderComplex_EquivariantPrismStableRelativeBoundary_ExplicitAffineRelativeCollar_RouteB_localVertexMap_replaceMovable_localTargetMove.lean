-- Prove2me | Theorems.hex_4a.hex_97.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_RouteB_localVertexMap_replaceMovable_localTargetMove
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.localVertexMap_replaceMovable_localTargetMove
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:58:47.460846+00:00
-- url     : https://prove2.me/theorems/4a9769f7-b03b-5113-8aae-49a0032a54b4
-- title:
--   Route B: local Vertex Map replace Movable local Target Move
-- statement:
--   Reconstructing the full assignment from `localTargetMove` realizes the target at every local
--   vertex, provided the target respects frozen sites.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBFacetWitnessRealization.lean#L74-L87
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBFacetWitnessRealization.lean#L74-L87

import Definitions.hex_c9.hex_74.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBSmallGenericPerturbation
import Definitions.hex_72.hex_67.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBSelectedVectorBlock
import Definitions.hex_81.hex_1e.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBFacetWitnessRealization
set_option autoImplicit true
open NRR
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB
open Parameters
open Polynomials
open RelativeGenericity
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
variable {p N₀ N₁ M L : Nat}
variable (hp : Nat.Prime p)
variable (C : RelativeAffineCellSystem hp N₀ N₁ M L)

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.localVertexMap_replaceMovable_localTargetMove
    (base : Assignment hp C) (q : C.Cell)
    (target : Fin (p + 1) → Fin p → Real)
    (hfrozen : LocalTargetRespectsFrozen hp C base q target) :
    localVertexMap hp C
        (replaceMovable hp C base (localTargetMove hp C base q target)) q =
      ⟨target⟩ := by sorry
