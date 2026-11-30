-- Prove2me | Theorems.hex_ba.hex_9d.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_RouteB_no_incidence_with_movableWitness_of_avoids_all_badSets
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.no_incidence_with_movableWitness_of_avoids_all_badSets
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:39:19.445036+00:00
-- url     : https://prove2.me/theorems/ba9de3d7-f0f8-5809-9602-e098a44ac7d5
-- title:
--   Route B: no incidence with movable Witness of avoids all bad Sets
-- statement:
--   Avoiding every case excludes every mixed positive-ray incidence that has a
--   positive movable witness.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBBadSetNullity.lean#L91-L113
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBBadSetNullity.lean#L91-L113

import Definitions.hex_28.hex_b6.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBAffineFibers
import Definitions.hex_fb.hex_be.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBFiniteAvoidance
import Definitions.hex_4e.hex_1a.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBBadSetNullity
set_option autoImplicit true
open NRR
open FoxNeuwirthOrderComplex
open MeasureTheory
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open Parameters
open Polynomials
open RelativeGenericity
variable {p N₀ N₁ M L : Nat}
variable (hp : Nat.Prime p)
variable (C : RelativeAffineCellSystem hp N₀ N₁ M L)

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.no_incidence_with_movableWitness_of_avoids_all_badSets
    (base : Assignment hp C) (x : MovableParameterSpace hp C)
    (havoid : ∀ κ : MixedFaceCase hp C,
      x ∉ mixedFaceBadSet hp C base κ) :
    ¬ ∃ (q : C.Cell) (w : StandardSimplex p)
        (i j : Fin (p + 1)),
        i ≠ j ∧ w i = 0 ∧ w j = 0 ∧
        (∀ r : Fin (p - 1),
          deviation hp
            (affineValue
              (localVertexMap hp C
                (assignmentOfMovableParameters hp C base x) q) w) r = 0) ∧
        0 < mean hp
          (affineValue
            (localVertexMap hp C
              (assignmentOfMovableParameters hp C base x) q) w) ∧
        HasPositiveMovableWitness hp C base x q w i j := by sorry
