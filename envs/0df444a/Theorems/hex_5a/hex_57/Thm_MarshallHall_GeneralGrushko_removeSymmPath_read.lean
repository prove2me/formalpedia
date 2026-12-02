-- Prove2me | Theorems.hex_5a.hex_57.Thm_MarshallHall_GeneralGrushko_removeSymmPath_read
-- name    : MarshallHall.GeneralGrushko.removeSymmPath_read
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:29:36.236159+00:00
-- url     : https://prove2.me/theorems/5a57acff-f3f2-5d62-9d56-b6208a950734
-- title:
--   General Grushko: remove Symm Path read
-- statement:
--   The General Grushko construction uses the remove Symm Path read property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoRemove.lean#L987-L1045
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoRemove.lean#L987-L1045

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

theorem MarshallHall.GeneralGrushko.removeSymmPath_read {v : V}
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V)) (ha : allArrowSource e₀ = v)
    (hn : allArrowTarget e₀ ≠ v) (color : Bool)
    (hmono : MonochromaticVertex L v color)
    {x y : Symmetrify V}
    (p : @Quiver.Path (Symmetrify V)
      (@Quiver.symmetrifyQuiver V qV) x y) :
    (@BinaryLabelling.symmPathRead G H (RemovedVertex v) _ _
      (removeQuiver e₀ ha hn)
      (removeHasReverse e₀ ha hn)
      (removeLabelling L e₀ ha hn color hmono) _ _
      (removeSymmPath e₀ ha hn p)) =
      (removePotential (v := v) L e₀ color (show V from x))⁻¹ *
        L.symmPathRead p *
        removePotential (v := v) L e₀ color (show V from y) := by sorry
