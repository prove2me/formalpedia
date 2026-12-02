-- Prove2me | Theorems.hex_c5.hex_96.Thm_MarshallHall_GeneralGrushko_foldAllArrow_card_add_two_le
-- name    : MarshallHall.GeneralGrushko.foldAllArrow_card_add_two_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:19:23.298866+00:00
-- url     : https://prove2.me/theorems/c5961a5f-5cb6-54f6-b4f5-90cb538e326d
-- title:
--   General Grushko: fold All Arrow card add two le
-- statement:
--   The General Grushko construction uses the fold All Arrow card add two le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFoldStep.lean#L421-L433
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFoldStep.lean#L421-L433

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

theorem MarshallHall.GeneralGrushko.foldAllArrow_card_add_two_le {a b : V} (e₀ : AllArrow (V := V))
    (hfree : allArrowReverse e₀ ≠ e₀) :
    Fintype.card (@AllArrow (foldVertex a b) (foldQuiver e₀)) + 2 ≤
      Fintype.card (AllArrow (V := V)) := by sorry
