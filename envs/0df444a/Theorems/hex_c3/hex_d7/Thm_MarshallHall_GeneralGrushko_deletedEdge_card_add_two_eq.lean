-- Prove2me | Theorems.hex_c3.hex_d7.Thm_MarshallHall_GeneralGrushko_deletedEdge_card_add_two_eq
-- name    : MarshallHall.GeneralGrushko.deletedEdge_card_add_two_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:17:55.414499+00:00
-- url     : https://prove2.me/theorems/c3d738cf-2da8-5837-a553-e9f2c9ee5da2
-- title:
--   General Grushko: deleted Edge card add two eq
-- statement:
--   The General Grushko construction uses the deleted Edge card add two eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFoldStep.lean#L117-L142
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFoldStep.lean#L117-L142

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

theorem MarshallHall.GeneralGrushko.deletedEdge_card_add_two_eq (E : Type v) [Fintype E]
    (e₀ e₀' : E) (hne : e₀ ≠ e₀') :
    Fintype.card (deletedEdge E e₀ e₀') + 2 = Fintype.card E := by sorry
