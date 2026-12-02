-- Prove2me | Theorems.hex_82.hex_47.Thm_MarshallHall_GeneralGrushko_unfoldLiftEdge_read
-- name    : MarshallHall.GeneralGrushko.unfoldLiftEdge_read
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:23:56.833568+00:00
-- url     : https://prove2.me/theorems/82474c65-c473-5852-a373-872e6d89962c
-- title:
--   General Grushko: unfold Lift Edge read
-- statement:
--   The General Grushko construction uses the unfold Lift Edge read property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoUnfold.lean#L864-L879
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoUnfold.lean#L864-L879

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

theorem MarshallHall.GeneralGrushko.unfoldLiftEdge_read
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V)) {x y : V} (e : x ⟶ y) :
    (@BinaryLabelling.pathRead G H (UnfoldVertex (allArrowSource e₀))
      _ _ (unfoldQuiver L e₀) (unfoldHasReverse L e₀)
      (unfoldLabelling L e₀) _ _ (unfoldLiftEdge L e₀ e)) =
      L.pathRead e.toPath := by sorry
