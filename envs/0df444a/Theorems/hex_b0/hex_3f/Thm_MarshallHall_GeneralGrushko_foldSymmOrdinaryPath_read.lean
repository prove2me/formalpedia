-- Prove2me | Theorems.hex_b0.hex_3f.Thm_MarshallHall_GeneralGrushko_foldSymmOrdinaryPath_read
-- name    : MarshallHall.GeneralGrushko.foldSymmOrdinaryPath_read
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:18:27.362232+00:00
-- url     : https://prove2.me/theorems/b03fa104-777c-5aac-a87b-ffa438965db2
-- title:
--   General Grushko: fold Symm Ordinary Path read
-- statement:
--   The General Grushko construction uses the fold Symm Ordinary Path read property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFoldStep.lean#L1082-L1125
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFoldStep.lean#L1082-L1125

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

theorem MarshallHall.GeneralGrushko.foldSymmOrdinaryPath_read {a b : V}
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V))
    {x y : Symmetrify V}
    (p : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V qV) x y)
    (hp : foldSymmPathAvoid e₀ p) :
    (@BinaryLabelling.pathRead G H (foldVertex a b)
      _ _ (foldQuiver e₀) (foldHasReverse e₀)
      (foldLabelling L e₀) _ _
      (foldSymmOrdinaryPath e₀ p hp)) =
      L.symmPathRead p := by sorry
