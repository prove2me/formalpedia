-- Prove2me | Theorems.hex_d0.hex_f4.Thm_MarshallHall_GeneralGrushko_removeEdgeLabel_read
-- name    : MarshallHall.GeneralGrushko.removeEdgeLabel_read
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:26:37.875814+00:00
-- url     : https://prove2.me/theorems/d0f4a260-1d67-5924-a024-b6a127586215
-- title:
--   General Grushko: remove Edge Label read
-- statement:
--   The General Grushko construction uses the remove Edge Label read property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoRemove.lean#L666-L714
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoRemove.lean#L666-L714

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

theorem MarshallHall.GeneralGrushko.removeEdgeLabel_read {v : V}
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V)) (ha : allArrowSource e₀ = v)
    (hn : allArrowTarget e₀ ≠ v) (color : Bool)
    (hmono : MonochromaticVertex L v color)
    (e : RemovedEdge (V := V) e₀) :
    separatedMap (removeEdgeLabel L e₀ ha hn color hmono e) =
      (removePotential (v := v) L e₀ color (allArrowSource e.1))⁻¹ *
        separatedMap (allArrowLabel L e.1) *
        removePotential (v := v) L e₀ color (allArrowTarget e.1) := by sorry
