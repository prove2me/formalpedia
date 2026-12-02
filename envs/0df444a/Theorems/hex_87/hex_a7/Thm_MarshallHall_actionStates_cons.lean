-- Prove2me | Theorems.hex_87.hex_a7.Thm_MarshallHall_actionStates_cons
-- name    : MarshallHall.actionStates_cons
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T07:54:39.447045+00:00
-- url     : https://prove2.me/theorems/87a7d2e7-1b59-5b01-a598-dff03a333bc0
-- title:
--   Marshall Hall: action States cons
-- statement:
--   The Marshall Hall construction uses the action States cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/FiniteCore.lean#L50-L51
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/FiniteCore.lean#L50-L51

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

theorem MarshallHall.actionStates_cons (x : α × Bool) (w : List (α × Bool)) :
    actionStates (x :: w) = actionStates w ++ [signedLetter x * wordValue w] := by sorry

attribute [defeq] MarshallHall.actionStates_cons
