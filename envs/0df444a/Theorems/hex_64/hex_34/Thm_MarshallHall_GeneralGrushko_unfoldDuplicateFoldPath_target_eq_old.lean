-- Prove2me | Theorems.hex_64.hex_34.Thm_MarshallHall_GeneralGrushko_unfoldDuplicateFoldPath_target_eq_old
-- name    : MarshallHall.GeneralGrushko.unfoldDuplicateFoldPath_target_eq_old
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:27:52.958131+00:00
-- url     : https://prove2.me/theorems/6434d5f9-2db1-5bcd-b41c-89fd1b72486f
-- title:
--   General Grushko: unfold Duplicate Fold Path target eq old
-- statement:
--   The General Grushko construction uses the unfold Duplicate Fold Path target eq old property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoUnfold.lean#L1518-L1530
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoUnfold.lean#L1518-L1530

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

theorem MarshallHall.GeneralGrushko.unfoldDuplicateFoldPath_target_eq_old
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V))
    (q : @Quiver.Path (Symmetrify V)
      (@Quiver.symmetrifyQuiver V _)
      (show V from allArrowTarget e₀)
      (show V from allArrowSource e₀))
    (hq : L.symmIsMonochromatic q (unfoldEdgeColor L e₀)) :
    unfoldVertexAt L (allArrowSource e₀) e₀
        (show V from allArrowSource e₀) (unfoldEdgeColor L e₀) =
      unfoldOld (allArrowSource e₀) := by sorry
