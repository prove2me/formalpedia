-- Prove2me | Theorems.hex_4f.hex_dd.Thm_MarshallHall_exists_wordValue_of_mem_allActionStates
-- name    : MarshallHall.exists_wordValue_of_mem_allActionStates
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T07:55:19.86026+00:00
-- url     : https://prove2.me/theorems/4fddb64c-51bc-5f34-a0ed-2ed6f4c91c1c
-- title:
--   Marshall Hall: exists word Value of mem all Action States
-- statement:
--   The Marshall Hall construction uses the exists word Value of mem all Action States property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/FiniteCore.lean#L174-L191
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/FiniteCore.lean#L174-L191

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

theorem MarshallHall.exists_wordValue_of_mem_allActionStates (u : List (α × Bool))
    {x : FreeGroup α} (hx : x ∈ allActionStates u) :
    ∃ v ∈ List.tails u, x = wordValue v := by sorry
