-- Prove2me | Theorems.hex_76.hex_5f.Thm_MarshallHall_GeneralGrushko_removePath_read
-- name    : MarshallHall.GeneralGrushko.removePath_read
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:26:48.310316+00:00
-- url     : https://prove2.me/theorems/765fda97-ec64-5097-a42b-28bb26c7a0f5
-- title:
--   General Grushko: remove Path read
-- statement:
--   The General Grushko construction uses the remove Path read property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoRemove.lean#L813-L863
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoRemove.lean#L813-L863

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

theorem MarshallHall.GeneralGrushko.removePath_read {v : V}
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V)) (ha : allArrowSource e₀ = v)
    (hn : allArrowTarget e₀ ≠ v) (color : Bool)
    (hmono : MonochromaticVertex L v color)
    {x y : V} (p : @Quiver.Path V qV x y) :
    (@BinaryLabelling.pathRead G H (RemovedVertex v) _ _
      (removeQuiver e₀ ha hn) (removeHasReverse e₀ ha hn)
      (removeLabelling L e₀ ha hn color hmono) _ _
      (removePath e₀ ha hn p)) =
      (removePotential (v := v) L e₀ color x)⁻¹ *
        L.pathRead p *
        removePotential (v := v) L e₀ color y := by sorry
