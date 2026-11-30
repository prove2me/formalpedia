-- Prove2me | Theorems.hex_a7.hex_90.Thm_Scott1982_InfoSys_LamCon_subset
-- name    : Scott1982.InfoSys.LamCon_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:16:21.859766+00:00
-- url     : https://prove2.me/theorems/a790f79d-b121-4fc0-a368-56b8bc364452
-- title:
--   Info Sys: Lam Con subset
-- statement:
--   The Info Sys construction uses the Lam Con subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid82.lean#L416-L443
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid82.lean#L416-L443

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

theorem Scott1982.InfoSys.LamCon_subset {u : Finset (RawLamToken α)} (hu : LamCon A u) :
    ∀ {v}, v ⊆ u → LamCon A v := by sorry
