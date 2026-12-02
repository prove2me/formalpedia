-- Prove2me | Theorems.hex_4e.hex_83.Thm_MarshallHall_coreStateSet_finite
-- name    : MarshallHall.coreStateSet_finite
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T07:55:16.952284+00:00
-- url     : https://prove2.me/theorems/4e8398ee-7ed1-58dc-bacf-824512c26c1a
-- title:
--   Marshall Hall: core State Set finite
-- statement:
--   The Marshall Hall construction uses the core State Set finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/Separation.lean#L22-L25
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/Separation.lean#L22-L25

import Definitions.hex_40.hex_58.Def_MarshallHall_FiniteCore
import Mathlib.GroupTheory.Finiteness
import Definitions.hex_75.hex_66.Def_MarshallHall_Separation
set_option autoImplicit true
open Set Function
noncomputable section
open MarshallHall
universe u
variable {α : Type u}

theorem MarshallHall.coreStateSet_finite [DecidableEq α]
    (H : Subgroup (FreeGroup α)) (S : Finset (FreeGroup α)) (g : FreeGroup α) :
    (coreStateSet H S g).Finite := by sorry
