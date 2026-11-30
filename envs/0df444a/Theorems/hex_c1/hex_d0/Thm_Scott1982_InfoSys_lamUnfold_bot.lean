-- Prove2me | Theorems.hex_c1.hex_d0.Thm_Scott1982_InfoSys_lamUnfold_bot
-- name    : Scott1982.InfoSys.lamUnfold_bot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:25:01.093811+00:00
-- url     : https://prove2.me/theorems/c1d0f12a-a826-5363-875a-d21dbf3defa4
-- title:
--   Info Sys: lam Unfold bot
-- statement:
--   The Info Sys construction uses the lam Unfold bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid82.lean#L2413-L2413
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid82.lean#L2413-L2413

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

theorem Scott1982.InfoSys.lamUnfold_bot : lamUnfold A (lamDBot A) = SumToken.bot := by sorry
