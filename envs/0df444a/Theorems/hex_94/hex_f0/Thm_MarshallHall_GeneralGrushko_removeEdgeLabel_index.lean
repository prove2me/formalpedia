-- Prove2me | Theorems.hex_94.hex_f0.Thm_MarshallHall_GeneralGrushko_removeEdgeLabel_index
-- name    : MarshallHall.GeneralGrushko.removeEdgeLabel_index
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:29:27.528775+00:00
-- url     : https://prove2.me/theorems/94f086e9-fa1e-5dd3-8d55-41e76cb243f8
-- title:
--   General Grushko: remove Edge Label index
-- statement:
--   The General Grushko construction uses the remove Edge Label index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoRemove.lean#L357-L389
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoRemove.lean#L357-L389

import Definitions.hex_ec.hex_15.Def_MarshallHall_GrushkoEdge
import Definitions.hex_80.hex_42.Def_MarshallHall_GrushkoRemove
set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {G H : Type u} [Group G] [Group H]
  {V : Type v} [Fintype V] [qV : Quiver V]
  [hV : HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]

theorem MarshallHall.GeneralGrushko.removeEdgeLabel_index {v : V}
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V)) (ha : allArrowSource e₀ = v)
    (hn : allArrowTarget e₀ ≠ v) (color : Bool)
    (hmono : MonochromaticVertex L v color)
    (e : RemovedEdge (V := V) e₀) :
    binarySumIndex (G := G) (H := H)
        (removeEdgeLabel L e₀ ha hn color hmono e) =
    binarySumIndex (G := G) (H := H) (allArrowLabel L e.1) := by sorry
