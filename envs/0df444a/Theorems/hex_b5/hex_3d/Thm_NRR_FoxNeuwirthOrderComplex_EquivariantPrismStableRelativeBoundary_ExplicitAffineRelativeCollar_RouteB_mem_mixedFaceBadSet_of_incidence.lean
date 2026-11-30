-- Prove2me | Theorems.hex_b5.hex_3d.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismStableRelativeBoundary_ExplicitAffineRelativeCollar_RouteB_mem_mixedFaceBadSet_of_incidence
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.mem_mixedFaceBadSet_of_incidence
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:49:18.685676+00:00
-- url     : https://prove2.me/theorems/b53d1add-fcdd-5126-b9b5-ee9a7e38a98d
-- title:
--   Route B: mem mixed Face Bad Set of incidence
-- statement:
--   Every codimension-two positive-ray failure with a positive movable witness
--   belongs to one of the finite bad sets.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBMixedFaceIncidence.lean#L103-L131
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBMixedFaceIncidence.lean#L103-L131

import Definitions.hex_ec.hex_36.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBMovableParameterSpace
import Definitions.hex_1d.hex_be.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBMixedFaceIncidence
set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
open NRR
open FoxNeuwirthOrderComplex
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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantPrismStableRelativeBoundary.ExplicitAffineRelativeCollar.RouteB.mem_mixedFaceBadSet_of_incidence
    (base : Assignment hp C) (x : MovableParameterSpace hp C)
    (q : C.Cell) (w : StandardSimplex p)
    (i j : Fin (p + 1)) (hij : i ≠ j)
    (hi : w i = 0) (hj : w j = 0)
    (hdev : ∀ r : Fin (p - 1),
      deviation hp
        (affineValue
          (Polynomials.localVertexMap hp C
            (assignmentOfMovableParameters hp C base x) q) w) r = 0)
    (hmean : 0 < mean hp
      (affineValue
        (Polynomials.localVertexMap hp C
          (assignmentOfMovableParameters hp C base x) q) w))
    (hmovable : HasPositiveMovableWitness hp C base x q w i j) :
    ∃ κ : MixedFaceCase hp C, x ∈ mixedFaceBadSet hp C base κ := by sorry
