-- Prove2me | Theorems.hex_66.hex_0d.Thm_MarshallHall_GeneralGrushko_removeSymmEdgePath_read
-- name    : MarshallHall.GeneralGrushko.removeSymmEdgePath_read
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:26:51.474624+00:00
-- url     : https://prove2.me/theorems/660df897-9b24-5f87-8ce7-045b38bed5c4
-- title:
--   General Grushko: remove Symm Edge Path read
-- statement:
--   The General Grushko construction uses the remove Symm Edge Path read property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoRemove.lean#L941-L985
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoRemove.lean#L941-L985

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

theorem MarshallHall.GeneralGrushko.removeSymmEdgePath_read {v : V}
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V)) (ha : allArrowSource e₀ = v)
    (hn : allArrowTarget e₀ ≠ v) (color : Bool)
    (hmono : MonochromaticVertex L v color)
    {x y : Symmetrify V}
    (e : @Quiver.Hom (Symmetrify V)
      (@Quiver.symmetrifyQuiver V qV) x y) :
    (@BinaryLabelling.symmPathRead G H (RemovedVertex v) _ _
      (removeQuiver e₀ ha hn)
      (removeHasReverse e₀ ha hn)
      (removeLabelling L e₀ ha hn color hmono) _ _
      (removeSymmEdgePath e₀ ha hn e)) =
      (removePotential (v := v) L e₀ color (show V from x))⁻¹ *
        separatedMap (L.symmLabel e) *
        removePotential (v := v) L e₀ color (show V from y) := by sorry
