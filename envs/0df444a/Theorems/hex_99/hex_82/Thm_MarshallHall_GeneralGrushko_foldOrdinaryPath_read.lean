-- Prove2me | Theorems.hex_99.hex_82.Thm_MarshallHall_GeneralGrushko_foldOrdinaryPath_read
-- name    : MarshallHall.GeneralGrushko.foldOrdinaryPath_read
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:18:08.984985+00:00
-- url     : https://prove2.me/theorems/9982b609-348f-50c9-bf6e-47b8de9e3590
-- title:
--   General Grushko: fold Ordinary Path read
-- statement:
--   The General Grushko construction uses the fold Ordinary Path read property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFoldStep.lean#L669-L677
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFoldStep.lean#L669-L677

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

theorem MarshallHall.GeneralGrushko.foldOrdinaryPath_read {a b : V} (L : BinaryLabelling (G := G)
    (H := H) (V := V)) (e₀ : AllArrow (V := V))
    {x y : V} (p : @Quiver.Path V _ x y) (hp : foldPathAvoid e₀ p) :
    (@BinaryLabelling.pathRead G H (foldVertex a b)
      _ _ (foldQuiver e₀) (foldHasReverse e₀)
      (foldLabelling L e₀)
      _ _
      (foldOrdinaryPath e₀ p hp)) = L.pathRead p := by sorry
