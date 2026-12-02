-- Prove2me | Theorems.hex_69.hex_5b.Thm_MarshallHall_GeneralGrushko_unfoldOriginalEdge_label
-- name    : MarshallHall.GeneralGrushko.unfoldOriginalEdge_label
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:27:08.462508+00:00
-- url     : https://prove2.me/theorems/695bc47c-2257-5af4-a965-31431438daea
-- title:
--   General Grushko: unfold Original Edge label
-- statement:
--   The General Grushko construction uses the unfold Original Edge label property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoUnfold.lean#L329-L333
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoUnfold.lean#L329-L333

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

theorem MarshallHall.GeneralGrushko.unfoldOriginalEdge_label
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V)) {x y : V} (e : x ⟶ y) :
    unfoldEdgeLabel L e₀ (Sum.inl (allArrowOf e)) = L.label e := by sorry
