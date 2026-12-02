-- Prove2me | Theorems.hex_84.hex_fd.Thm_MarshallHall_GeneralGrushko_unfoldDuplicateFoldPath_read
-- name    : MarshallHall.GeneralGrushko.unfoldDuplicateFoldPath_read
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:25:06.058346+00:00
-- url     : https://prove2.me/theorems/84fd0fd2-aaed-5730-be40-aec9f2e3d6ba
-- title:
--   General Grushko: unfold Duplicate Fold Path read
-- statement:
--   The General Grushko construction uses the unfold Duplicate Fold Path read property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoUnfold.lean#L1433-L1482
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoUnfold.lean#L1433-L1482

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

theorem MarshallHall.GeneralGrushko.unfoldDuplicateFoldPath_read
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V))
    {b : Symmetrify V}
    (q : @Quiver.Path (Symmetrify V)
      (@Quiver.symmetrifyQuiver V _) (show V from allArrowTarget e₀) b)
    (hq : L.symmIsMonochromatic q (unfoldEdgeColor L e₀)) :
    letI : Quiver (UnfoldVertex (allArrowSource e₀)) := unfoldQuiver L e₀
    letI : HasInvolutiveReverse (UnfoldVertex (allArrowSource e₀)) :=
      unfoldHasReverse L e₀
    (unfoldLabelling L e₀).symmPathRead
      (unfoldDuplicateFoldPath L e₀ q hq) =
      separatedMap (allArrowLabel L e₀) * L.symmPathRead q := by sorry
