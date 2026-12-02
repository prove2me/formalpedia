-- Prove2me | Theorems.hex_ae.hex_14.Thm_MarshallHall_mem_corePoints_of_generator
-- name    : MarshallHall.mem_corePoints_of_generator
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T07:54:57.974375+00:00
-- url     : https://prove2.me/theorems/ae14f3fd-daa7-5c8d-9af5-3e05f36ccad9
-- title:
--   Marshall Hall: mem core Points of generator
-- statement:
--   The Marshall Hall construction uses the mem core Points of generator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/FiniteCore.lean#L130-L134
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/FiniteCore.lean#L130-L134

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

theorem MarshallHall.mem_corePoints_of_generator [DecidableEq (FreeGroup α)]
    {S : Finset (FreeGroup α)} {g s : FreeGroup α}
    (hs : s ∈ S) (x : FreeGroup α) (hx : x ∈ allActionStates s.toWord) :
    x ∈ corePoints S g := by sorry
