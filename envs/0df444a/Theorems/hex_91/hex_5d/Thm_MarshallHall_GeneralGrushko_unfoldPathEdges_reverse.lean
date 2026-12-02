-- Prove2me | Theorems.hex_91.hex_5d.Thm_MarshallHall_GeneralGrushko_unfoldPathEdges_reverse
-- name    : MarshallHall.GeneralGrushko.unfoldPathEdges_reverse
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:25:02.532188+00:00
-- url     : https://prove2.me/theorems/915d35a6-919a-57ad-89d5-99d5c381ab6c
-- title:
--   General Grushko: unfold Path Edges reverse
-- statement:
--   The General Grushko construction uses the unfold Path Edges reverse property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoUnfold.lean#L1212-L1238
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoUnfold.lean#L1212-L1238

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

theorem MarshallHall.GeneralGrushko.unfoldPathEdges_reverse
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V))
    {x y : UnfoldVertex (allArrowSource e₀)}
    (p : @Quiver.Path (UnfoldVertex (allArrowSource e₀))
      (unfoldQuiver L e₀) x y) :
    unfoldPathEdges L e₀
        (@Quiver.Path.reverse (UnfoldVertex (allArrowSource e₀))
          (unfoldQuiver L e₀) (unfoldHasReverse L e₀).toHasReverse _ _ p) =
      (unfoldPathEdges L e₀ p).reverse.map unfoldEdgeReverse := by sorry
