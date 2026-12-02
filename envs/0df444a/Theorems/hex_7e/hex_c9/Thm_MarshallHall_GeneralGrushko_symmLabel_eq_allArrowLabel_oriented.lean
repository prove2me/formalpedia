-- Prove2me | Theorems.hex_7e.hex_c9.Thm_MarshallHall_GeneralGrushko_symmLabel_eq_allArrowLabel_oriented
-- name    : MarshallHall.GeneralGrushko.symmLabel_eq_allArrowLabel_oriented
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:18:12.353176+00:00
-- url     : https://prove2.me/theorems/7ec9dfaf-b83e-52f9-b55c-956fa66fbcdb
-- title:
--   General Grushko: symm Label eq all Arrow Label oriented
-- statement:
--   The General Grushko construction uses the symm Label eq all Arrow Label oriented property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFoldStep.lean#L855-L863
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFoldStep.lean#L855-L863

import Definitions.hex_98.hex_7c.Def_MarshallHall_GrushkoGraph
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic
import Definitions.hex_3d.hex_60.Def_MarshallHall_GrushkoFoldStep
set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {V : Type u} [Fintype V]
variable {G H : Type v} [Group G] [Group H]
  [qV : Quiver V] [hV : HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]

theorem MarshallHall.GeneralGrushko.symmLabel_eq_allArrowLabel_oriented
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    {x y : Symmetrify V}
    (e : @Quiver.Hom (Symmetrify V) (@Quiver.symmetrifyQuiver V qV) x y) :
    L.symmLabel e = allArrowLabel L (symmOrientedArrow e) := by sorry
