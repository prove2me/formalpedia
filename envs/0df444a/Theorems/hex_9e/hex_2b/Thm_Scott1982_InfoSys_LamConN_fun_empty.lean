-- Prove2me | Theorems.hex_9e.hex_2b.Thm_Scott1982_InfoSys_LamConN_fun_empty
-- name    : Scott1982.InfoSys.LamConN_fun_empty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:19:30.891238+00:00
-- url     : https://prove2.me/theorems/9e2b974f-afc5-53f5-96c7-49f916508795
-- title:
--   Info Sys: Lam Con N fun empty
-- statement:
--   The Info Sys construction uses the Lam Con N fun empty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid82.lean#L694-L701
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid82.lean#L694-L701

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

theorem Scott1982.InfoSys.LamConN_fun_empty {n : ℕ} {u : Finset (RawLamToken α)}
    (hu : LamConN A n u) (hne : lamAtomFinset u ≠ ∅) : lamFunFinset u = ∅ := by sorry
