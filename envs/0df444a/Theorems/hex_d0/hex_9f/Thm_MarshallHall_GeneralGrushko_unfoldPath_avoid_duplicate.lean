-- Prove2me | Theorems.hex_d0.hex_9f.Thm_MarshallHall_GeneralGrushko_unfoldPath_avoid_duplicate
-- name    : MarshallHall.GeneralGrushko.unfoldPath_avoid_duplicate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:25:05.493635+00:00
-- url     : https://prove2.me/theorems/d09f6cb2-a71d-5ea7-b415-59a9072759bd
-- title:
--   General Grushko: unfold Path avoid duplicate
-- statement:
--   The General Grushko construction uses the unfold Path avoid duplicate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoUnfold.lean#L1349-L1405
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoUnfold.lean#L1349-L1405

import Definitions.hex_ec.hex_15.Def_MarshallHall_GrushkoEdge
import Definitions.hex_40.hex_54.Def_MarshallHall_GrushkoUnfold
set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {G H : Type v} [Group G] [Group H]
  {V : Type u} [Fintype V] [Quiver V] [HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]

theorem MarshallHall.GeneralGrushko.unfoldPath_avoid_duplicate
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V))
    {x y : UnfoldVertex (allArrowSource e₀)}
    (r : @Quiver.Path (UnfoldVertex (allArrowSource e₀))
      (unfoldQuiver L e₀) x y)
    (hr : ∀ z ∈ unfoldPathEdges L e₀ r,
      ∃ f : AllArrow (V := V), z = Sum.inl f) :
    letI : Quiver (UnfoldVertex (allArrowSource e₀)) := unfoldQuiver L e₀
    letI : HasInvolutiveReverse (UnfoldVertex (allArrowSource e₀)) :=
      unfoldHasReverse L e₀
    foldSymmPathAvoid (qV := unfoldQuiver L e₀)
      (allArrowOf (unfoldDuplicateForward L e₀))
      ((@Quiver.Symmetrify.of (UnfoldVertex (allArrowSource e₀))
        (unfoldQuiver L e₀)).mapPath r) := by sorry
