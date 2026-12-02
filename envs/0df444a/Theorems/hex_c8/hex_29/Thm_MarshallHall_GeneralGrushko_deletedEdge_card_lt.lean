-- Prove2me | Theorems.hex_c8.hex_29.Thm_MarshallHall_GeneralGrushko_deletedEdge_card_lt
-- name    : MarshallHall.GeneralGrushko.deletedEdge_card_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:19:01.058248+00:00
-- url     : https://prove2.me/theorems/c82956cf-e3b7-591e-a097-0c9bdb6c92e0
-- title:
--   General Grushko: deleted Edge card lt
-- statement:
--   The General Grushko construction uses the deleted Edge card lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFoldStep.lean#L63-L74
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoFoldStep.lean#L63-L74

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

theorem MarshallHall.GeneralGrushko.deletedEdge_card_lt (E : Type v) [Fintype E]
    (e₀ e₀' : E) :
    Fintype.card (deletedEdge E e₀ e₀') < Fintype.card E := by sorry
