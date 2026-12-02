-- Prove2me | Theorems.hex_a5.hex_4c.Thm_MarshallHall_mem_corePoints_of_separating
-- name    : MarshallHall.mem_corePoints_of_separating
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T07:54:46.065669+00:00
-- url     : https://prove2.me/theorems/a54c6c47-1900-517c-afa7-bbb79b326f18
-- title:
--   Marshall Hall: mem core Points of separating
-- statement:
--   The Marshall Hall construction uses the mem core Points of separating property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/FiniteCore.lean#L136-L139
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/FiniteCore.lean#L136-L139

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

theorem MarshallHall.mem_corePoints_of_separating [DecidableEq (FreeGroup α)]
    {S : Finset (FreeGroup α)} {g x : FreeGroup α}
    (hx : x ∈ allActionStates g.toWord) : x ∈ corePoints S g := by sorry
