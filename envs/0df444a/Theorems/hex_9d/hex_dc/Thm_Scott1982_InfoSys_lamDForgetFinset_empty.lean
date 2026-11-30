-- Prove2me | Theorems.hex_9d.hex_dc.Thm_Scott1982_InfoSys_lamDForgetFinset_empty
-- name    : Scott1982.InfoSys.lamDForgetFinset_empty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:16:45.813868+00:00
-- url     : https://prove2.me/theorems/9ddc459d-f3e7-522d-816e-e0d7577b0338
-- title:
--   Info Sys: lam DForget Finset empty
-- statement:
--   The Info Sys construction uses the lam DForget Finset empty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid82.lean#L2204-L2205
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid82.lean#L2204-L2205

import Definitions.hex_a0.hex_4f.Def_Scott1982_FunctionSpace
import Definitions.hex_01.hex_00.Def_Scott1982_Sum
import Mathlib.Data.Finset.Card
import Definitions.hex_58.hex_89.Def_Scott1982_Factoid82
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
variable {α : Type*} [DecidableEq α]
variable (A : InfoSys α)

theorem Scott1982.InfoSys.lamDForgetFinset_empty : lamDForgetFinset A (∅ : Finset (LamDToken A)) = ∅ := by sorry
