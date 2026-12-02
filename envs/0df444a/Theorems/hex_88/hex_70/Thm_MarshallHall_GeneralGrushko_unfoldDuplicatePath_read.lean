-- Prove2me | Theorems.hex_88.hex_70.Thm_MarshallHall_GeneralGrushko_unfoldDuplicatePath_read
-- name    : MarshallHall.GeneralGrushko.unfoldDuplicatePath_read
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:27:42.019069+00:00
-- url     : https://prove2.me/theorems/8870070c-a4d0-59aa-8049-e25a3605973c
-- title:
--   General Grushko: unfold Duplicate Path read
-- statement:
--   The General Grushko construction uses the unfold Duplicate Path read property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoUnfold.lean#L1155-L1173
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoUnfold.lean#L1155-L1173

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

theorem MarshallHall.GeneralGrushko.unfoldDuplicatePath_read
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V))
    {b : Symmetrify V}
    (q : @Quiver.Path (Symmetrify V)
      (@Quiver.symmetrifyQuiver V _) (show V from allArrowTarget e₀) b)
    (hq : L.symmIsMonochromatic q (unfoldEdgeColor L e₀)) :
    (@BinaryLabelling.pathRead G H (UnfoldVertex (allArrowSource e₀))
      _ _ (unfoldQuiver L e₀) (unfoldHasReverse L e₀)
      (unfoldLabelling L e₀) _ _
      (unfoldDuplicatePath L e₀ q hq)) =
      separatedMap (allArrowLabel L e₀) * L.symmPathRead q := by sorry
