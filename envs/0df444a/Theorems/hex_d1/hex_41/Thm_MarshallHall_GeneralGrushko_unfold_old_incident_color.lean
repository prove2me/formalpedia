-- Prove2me | Theorems.hex_d1.hex_41.Thm_MarshallHall_GeneralGrushko_unfold_old_incident_color
-- name    : MarshallHall.GeneralGrushko.unfold_old_incident_color
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:24:17.211483+00:00
-- url     : https://prove2.me/theorems/d141e116-e850-5385-91bb-3f03ebb37770
-- title:
--   General Grushko: unfold old incident color
-- statement:
--   The General Grushko construction uses the unfold old incident color property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoUnfold.lean#L282-L316
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoUnfold.lean#L282-L316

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

theorem MarshallHall.GeneralGrushko.unfold_old_incident_color
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V))
    (e : @AllArrow (UnfoldVertex (allArrowSource e₀))
      (unfoldQuiver L e₀))
    (h : unfoldOldIncident L e₀ e) :
    binarySumIndex (G := G) (H := H)
        (unfoldEdgeLabel L e₀ e.2.2.1) =
      unfoldEdgeColor L e₀ := by sorry
