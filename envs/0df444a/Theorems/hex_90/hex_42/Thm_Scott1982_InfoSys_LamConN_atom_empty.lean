-- Prove2me | Theorems.hex_90.hex_42.Thm_Scott1982_InfoSys_LamConN_atom_empty
-- name    : Scott1982.InfoSys.LamConN_atom_empty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:19:31.546021+00:00
-- url     : https://prove2.me/theorems/9042df41-c5b6-52af-be36-d455c223cc9b
-- title:
--   Info Sys: Lam Con N atom empty
-- statement:
--   The Info Sys construction uses the Lam Con N atom empty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid82.lean#L703-L710
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid82.lean#L703-L710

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

theorem Scott1982.InfoSys.LamConN_atom_empty {n : ℕ} {u : Finset (RawLamToken α)}
    (hu : LamConN A n u) (hne : lamFunFinset u ≠ ∅) : lamAtomFinset u = ∅ := by sorry
