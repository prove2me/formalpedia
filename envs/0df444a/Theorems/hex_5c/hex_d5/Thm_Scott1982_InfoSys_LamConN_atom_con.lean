-- Prove2me | Theorems.hex_5c.hex_d5.Thm_Scott1982_InfoSys_LamConN_atom_con
-- name    : Scott1982.InfoSys.LamConN_atom_con
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:19:51.214963+00:00
-- url     : https://prove2.me/theorems/5cd59be7-895f-4b26-b86f-fc96d6d45f4d
-- title:
--   Info Sys: Lam Con N atom con
-- statement:
--   The Info Sys construction uses the Lam Con N atom con property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid82.lean#L712-L719
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid82.lean#L712-L719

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

theorem Scott1982.InfoSys.LamConN_atom_con {n : ℕ} {u : Finset (RawLamToken α)}
    (hu : LamConN A n u) (hne : lamAtomFinset u ≠ ∅) : lamAtomFinset u ∈ A.Con := by sorry
