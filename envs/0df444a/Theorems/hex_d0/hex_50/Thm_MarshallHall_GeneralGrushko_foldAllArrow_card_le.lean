-- Prove2me | Theorems.hex_d0.hex_50.Thm_MarshallHall_GeneralGrushko_foldAllArrow_card_le
-- name    : MarshallHall.GeneralGrushko.foldAllArrow_card_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:19:19.501852+00:00
-- url     : https://prove2.me/theorems/d0502ee4-ce33-5344-8201-c79d323921ac
-- title:
--   General Grushko: fold All Arrow card le
-- statement:
--   The General Grushko construction uses the fold All Arrow card le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFoldStep.lean#L411-L419
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFoldStep.lean#L411-L419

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

theorem MarshallHall.GeneralGrushko.foldAllArrow_card_le {a b : V} (e₀ : AllArrow (V := V)) :
    Fintype.card (@AllArrow (foldVertex a b) (foldQuiver e₀)) ≤
      Fintype.card (AllArrow (V := V)) := by sorry
