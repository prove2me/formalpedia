-- Prove2me | Theorems.hex_80.hex_24.Thm_MarshallHall_allActionStates_tail_mem
-- name    : MarshallHall.allActionStates_tail_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T07:54:41.39216+00:00
-- url     : https://prove2.me/theorems/80247483-94c1-53ef-8fd6-96211f02ed27
-- title:
--   Marshall Hall: all Action States tail mem
-- statement:
--   The Marshall Hall construction uses the all Action States tail mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/FiniteCore.lean#L105-L118
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/FiniteCore.lean#L105-L118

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

theorem MarshallHall.allActionStates_tail_mem (w u : List (α × Bool))
    (hu : u ∈ List.tails w) :
    ∀ x ∈ actionStates u, x ∈ allActionStates w := by sorry
