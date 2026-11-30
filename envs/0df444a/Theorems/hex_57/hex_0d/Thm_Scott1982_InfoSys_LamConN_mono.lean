-- Prove2me | Theorems.hex_57.hex_0d.Thm_Scott1982_InfoSys_LamConN_mono
-- name    : Scott1982.InfoSys.LamConN_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:12:28.789752+00:00
-- url     : https://prove2.me/theorems/570df955-a4a8-402f-82dc-56f557bd85d5
-- title:
--   Info Sys: Lam Con N mono
-- statement:
--   The Info Sys construction uses the Lam Con N mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid82.lean#L374-L378
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid82.lean#L374-L378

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

theorem Scott1982.InfoSys.LamConN_mono {n m : ℕ} (hmn : n ≤ m) {u : Finset (RawLamToken α)}
    (hu : LamConN A n u) : LamConN A m u := by sorry
