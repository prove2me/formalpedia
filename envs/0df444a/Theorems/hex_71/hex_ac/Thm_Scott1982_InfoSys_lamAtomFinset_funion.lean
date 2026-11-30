-- Prove2me | Theorems.hex_71.hex_ac.Thm_Scott1982_InfoSys_lamAtomFinset_funion
-- name    : Scott1982.InfoSys.lamAtomFinset_funion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:24:49.609128+00:00
-- url     : https://prove2.me/theorems/71ac4d12-73cb-4df0-b431-9e315a9170fb
-- title:
--   Info Sys: lam Atom Finset funion
-- statement:
--   The Info Sys construction uses the lam Atom Finset funion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid82.lean#L1523-L1535
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid82.lean#L1523-L1535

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

theorem Scott1982.InfoSys.lamAtomFinset_funion (u v : Finset (RawLamToken α)) :
    lamAtomFinset (u ∪' v) = lamAtomFinset u ∪' lamAtomFinset v := by sorry
