-- Prove2me | Theorems.hex_76.hex_fd.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_RouteB_exists_facetRegularityWitness_of_localTarget
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.exists_facetRegularityWitness_of_localTarget
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:58:52.59839+00:00
-- url     : https://prove2.me/theorems/76fd4b10-7ad4-5f14-b859-17074d0ffbe9
-- title:
--   Route B: exists facet Regularity Witness of local Target
-- statement:
--   A boundary-respecting local target with nonzero selected facet determinant gives the pointwise
--   witness consumed by `AllFacetRegularityWitnesses`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBFacetWitnessRealization.lean#L91-L101
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBFacetWitnessRealization.lean#L91-L101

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.exists_facetRegularityWitness_of_localTarget
    (base : Assignment hp C) (q : C.Cell) (k : Fin (p + 1))
    (target : Fin (p + 1) → Fin p → Real)
    (hfrozen : LocalTargetRespectsFrozen hp C base q target)
    (hdet : facetDeterminant hp (⟨target⟩ : VertexMap p) k ≠ 0) :
    ∃ x : MovableParameter hp C → Real,
      facetDeterminant hp
        (localVertexMap hp C (replaceMovable hp C base x) q) k ≠ 0 := by sorry
