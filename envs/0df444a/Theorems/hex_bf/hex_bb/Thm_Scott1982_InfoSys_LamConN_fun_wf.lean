-- Prove2me | Theorems.hex_bf.hex_bb.Thm_Scott1982_InfoSys_LamConN_fun_wf
-- name    : Scott1982.InfoSys.LamConN_fun_wf
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:16:40.52405+00:00
-- url     : https://prove2.me/theorems/bfbbad5e-09d6-49ae-ac5a-f969138664d8
-- title:
--   Info Sys: Lam Con N fun wf
-- statement:
--   The Info Sys construction uses the Lam Con N fun wf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid82.lean#L721-L741
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid82.lean#L721-L741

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

theorem Scott1982.InfoSys.LamConN_fun_wf {n : ℕ} {u : Finset (RawLamToken α)}
    {p : List (RawLamToken α) × List (RawLamToken α)}
    (hu : LamConN A (n + 1) u) (hp : p ∈ lamFunFinset u) :
    LamConN A n (listToFinset p.1) ∧ LamConN A n (listToFinset p.2) := by sorry
