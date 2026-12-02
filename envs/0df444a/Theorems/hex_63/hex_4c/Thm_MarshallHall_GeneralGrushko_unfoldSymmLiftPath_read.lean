-- Prove2me | Theorems.hex_63.hex_4c.Thm_MarshallHall_GeneralGrushko_unfoldSymmLiftPath_read
-- name    : MarshallHall.GeneralGrushko.unfoldSymmLiftPath_read
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:27:41.112949+00:00
-- url     : https://prove2.me/theorems/634c8d6d-914e-57eb-a2b1-649ca5f02d9c
-- title:
--   General Grushko: unfold Symm Lift Path read
-- statement:
--   The General Grushko construction uses the unfold Symm Lift Path read property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoUnfold.lean#L978-L999
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoUnfold.lean#L978-L999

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

theorem MarshallHall.GeneralGrushko.unfoldSymmLiftPath_read
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V)) {x y : Symmetrify V}
    (p : @Quiver.Path (Symmetrify V)
      (@Quiver.symmetrifyQuiver V _) x y) :
    (@BinaryLabelling.pathRead G H (UnfoldVertex (allArrowSource e₀))
      _ _ (unfoldQuiver L e₀) (unfoldHasReverse L e₀)
      (unfoldLabelling L e₀) _ _ (unfoldSymmLiftPath L e₀ p)) =
      L.symmPathRead p := by sorry
