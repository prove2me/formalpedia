-- Prove2me | Theorems.hex_b1.hex_8c.Thm_Scott1982_InfoSys_LamTokenEnt_of_mem
-- name    : Scott1982.InfoSys.LamTokenEnt_of_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:16:43.649252+00:00
-- url     : https://prove2.me/theorems/b18c5964-094b-5499-bd27-f233b5d0d2b6
-- title:
--   Info Sys: Lam Token Ent of mem
-- statement:
--   The Info Sys construction uses the Lam Token Ent of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid82.lean#L867-L869
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid82.lean#L867-L869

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

theorem Scott1982.InfoSys.LamTokenEnt_of_mem {u : Finset (LamToken A)} {p : LamToken A}
    (hu : LamTokenCon A u) (hp : p ∈ u) : LamTokenEnt A u p := by sorry
