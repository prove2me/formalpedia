-- Prove2me | Theorems.hex_d1.hex_02.Thm_Scott1982_InfoSys_LamConN_fun_FunCon_atom
-- name    : Scott1982.InfoSys.LamConN_fun_FunCon_atom
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:23:59.373387+00:00
-- url     : https://prove2.me/theorems/d102eb7a-441d-5fcc-9cd7-ba64342b0e59
-- title:
--   Info Sys: Lam Con N fun Fun Con atom
-- statement:
--   Full FunCon at stage `n+1` (uses `exists_FunCon` + atom-input lift).
--   Nested function tokens in the input union remain for the general `ent_con` argument.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid82.lean#L797-L812
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid82.lean#L797-L812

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

theorem Scott1982.InfoSys.LamConN_fun_FunCon_atom {n : ℕ} {u : Finset (RawLamToken α)}
    (hu : LamConN A (n + 1) u)
    {s : Finset (List (RawLamToken α) × List (RawLamToken α))}
    (hs : s ⊆ lamFunFinset u) (hIn : LamConN A n (lamInputUnion s))
    (hF : lamFunFinset (lamInputUnion s) = ∅) :
    LamConN A n (lamOutputUnion s) := by sorry
