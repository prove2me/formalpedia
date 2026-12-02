-- Prove2me | Theorems.hex_6d.hex_ed.Thm_MarshallHall_actionStates_subset_allActionStates
-- name    : MarshallHall.actionStates_subset_allActionStates
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T07:54:44.671304+00:00
-- url     : https://prove2.me/theorems/6dedec0a-4bc5-59bd-8673-544e9027dce8
-- title:
--   Marshall Hall: action States subset all Action States
-- statement:
--   The Marshall Hall construction uses the action States subset all Action States property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/FiniteCore.lean#L86-L99
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/FiniteCore.lean#L86-L99

import Definitions.hex_61.hex_7c.Def_MarshallHall_PartialAction
import Mathlib.GroupTheory.FreeGroup.Reduce
import Definitions.hex_40.hex_58.Def_MarshallHall_FiniteCore
set_option autoImplicit true
open Function
noncomputable section
open MarshallHall
universe u
variable {α : Type u}
variable [DecidableEq α]

theorem MarshallHall.actionStates_subset_allActionStates (w : List (α × Bool)) :
    ∀ x ∈ actionStates w, x ∈ allActionStates w := by sorry
