-- Prove2me | Theorems.hex_c1.hex_a0.Thm_Scott1982_InfoSys_LamConN_insert_of_ent_bot
-- name    : Scott1982.InfoSys.LamConN_insert_of_ent_bot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:24:16.953129+00:00
-- url     : https://prove2.me/theorems/c1a0a1a9-7ea2-5159-8044-f082fc823170
-- title:
--   Info Sys: Lam Con N insert of ent bot
-- statement:
--   The Info Sys construction uses the Lam Con N insert of ent bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid82.lean#L971-L973
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid82.lean#L971-L973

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

theorem Scott1982.InfoSys.LamConN_insert_of_ent_bot {n : ℕ} {u : Finset (RawLamToken α)}
    (ht : LamEntN A n u .bot) : LamConN A n (insert (.bot : RawLamToken α) u) := by sorry
