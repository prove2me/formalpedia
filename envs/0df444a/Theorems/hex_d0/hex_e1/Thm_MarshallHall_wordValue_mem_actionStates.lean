-- Prove2me | Theorems.hex_d0.hex_e1.Thm_MarshallHall_wordValue_mem_actionStates
-- name    : MarshallHall.wordValue_mem_actionStates
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T07:54:42.201843+00:00
-- url     : https://prove2.me/theorems/d0e1665a-ca3f-5093-8016-2cf52e72aad3
-- title:
--   Marshall Hall: word Value mem action States
-- statement:
--   The Marshall Hall construction uses the word Value mem action States property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/FiniteCore.lean#L70-L76
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/FiniteCore.lean#L70-L76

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

theorem MarshallHall.wordValue_mem_actionStates (w : List (α × Bool)) :
    wordValue w ∈ actionStates w := by sorry
