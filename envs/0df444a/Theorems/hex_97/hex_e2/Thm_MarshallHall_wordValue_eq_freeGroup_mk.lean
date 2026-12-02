-- Prove2me | Theorems.hex_97.hex_e2.Thm_MarshallHall_wordValue_eq_freeGroup_mk
-- name    : MarshallHall.wordValue_eq_freeGroup_mk
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T07:54:46.176563+00:00
-- url     : https://prove2.me/theorems/97e206b8-a0ab-5225-8c72-680e38ecf8c7
-- title:
--   Marshall Hall: word Value eq free Group mk
-- statement:
--   The Marshall Hall construction uses the word Value eq free Group mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/FiniteCore.lean#L54-L68
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/FiniteCore.lean#L54-L68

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

theorem MarshallHall.wordValue_eq_freeGroup_mk (w : List (α × Bool)) :
    wordValue w = FreeGroup.mk w := by sorry
