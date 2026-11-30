-- Prove2me | Theorems.hex_a4.hex_7b.Thm_Scott1982_InfoSys_LamConN_insert_of_ent_atom
-- name    : Scott1982.InfoSys.LamConN_insert_of_ent_atom
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:24:13.914138+00:00
-- url     : https://prove2.me/theorems/a47b222b-31fa-552c-9291-5003d2b302f1
-- title:
--   Info Sys: Lam Con N insert of ent atom
-- statement:
--   Inserting an entailed bot or atom preserves stage-`n` consistency.
--   Function-token `ent_con` (FunCon on `insert`) remains.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid82.lean#L957-L969
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid82.lean#L957-L969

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

theorem Scott1982.InfoSys.LamConN_insert_of_ent_atom {n : ℕ} {u : Finset (RawLamToken α)} {x : α}
    (ht : LamEntN A n u (.atom x)) : LamConN A n (insert (.atom x) u) := by sorry
