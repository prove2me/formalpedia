-- Prove2me | Theorems.hex_98.hex_0a.Thm_Scott1982_InfoSys_LamTokenEnt_bot
-- name    : Scott1982.InfoSys.LamTokenEnt_bot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:16:41.695076+00:00
-- url     : https://prove2.me/theorems/980ac4cd-46fb-54b4-88d9-2228286296a2
-- title:
--   Info Sys: Lam Token Ent bot
-- statement:
--   The Info Sys construction uses the Lam Token Ent bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid82.lean#L863-L865
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid82.lean#L863-L865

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

theorem Scott1982.InfoSys.LamTokenEnt_bot {u : Finset (LamToken A)} (hu : LamTokenCon A u) :
    LamTokenEnt A u (lamBot A) := by sorry
