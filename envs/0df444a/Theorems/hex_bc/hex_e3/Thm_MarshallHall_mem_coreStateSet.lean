-- Prove2me | Theorems.hex_bc.hex_e3.Thm_MarshallHall_mem_coreStateSet
-- name    : MarshallHall.mem_coreStateSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T07:55:00.924796+00:00
-- url     : https://prove2.me/theorems/bce343d2-18e4-51c2-9819-97fd51eeb182
-- title:
--   Marshall Hall: mem core State Set
-- statement:
--   The Marshall Hall construction uses the mem core State Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/Separation.lean#L27-L31
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/Separation.lean#L27-L31

import Definitions.hex_40.hex_58.Def_MarshallHall_FiniteCore
import Mathlib.GroupTheory.Finiteness
import Definitions.hex_75.hex_66.Def_MarshallHall_Separation
set_option autoImplicit true
open Set Function
noncomputable section
open MarshallHall
universe u
variable {α : Type u}

theorem MarshallHall.mem_coreStateSet [DecidableEq α]
    {H : Subgroup (FreeGroup α)} {S : Finset (FreeGroup α)} {g x : FreeGroup α}
    (hx : x ∈ corePoints S g) :
    (Quotient.mk'' x : LeftCosetQuotient H) ∈ coreStateSet H S g := by sorry
