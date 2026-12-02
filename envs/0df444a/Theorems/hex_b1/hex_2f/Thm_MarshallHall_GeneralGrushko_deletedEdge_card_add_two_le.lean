-- Prove2me | Theorems.hex_b1.hex_2f.Thm_MarshallHall_GeneralGrushko_deletedEdge_card_add_two_le
-- name    : MarshallHall.GeneralGrushko.deletedEdge_card_add_two_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:17:46.766127+00:00
-- url     : https://prove2.me/theorems/b12fb3dd-8da7-5966-ac61-be885205dc7a
-- title:
--   General Grushko: deleted Edge card add two le
-- statement:
--   The General Grushko construction uses the deleted Edge card add two le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFoldStep.lean#L76-L115
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFoldStep.lean#L76-L115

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

theorem MarshallHall.GeneralGrushko.deletedEdge_card_add_two_le (E : Type v) [Fintype E]
    (e₀ e₀' : E) (hne : e₀ ≠ e₀') :
    Fintype.card (deletedEdge E e₀ e₀') + 2 ≤ Fintype.card E := by sorry
