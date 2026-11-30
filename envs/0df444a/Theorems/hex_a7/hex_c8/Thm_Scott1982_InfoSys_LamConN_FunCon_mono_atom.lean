-- Prove2me | Theorems.hex_a7.hex_c8.Thm_Scott1982_InfoSys_LamConN_FunCon_mono_atom
-- name    : Scott1982.InfoSys.LamConN_FunCon_mono_atom
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:16:48.504926+00:00
-- url     : https://prove2.me/theorems/a7c82f56-6163-4edf-afe1-15b7bff9fece
-- title:
--   Info Sys: Lam Con N Fun Con mono atom
-- statement:
--   Apply a stage-`k` FunCon at stage `m ≥ k` when the input union has no function tokens.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid82.lean#L782-L793
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Factoid82.lean#L782-L793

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

theorem Scott1982.InfoSys.LamConN_FunCon_mono_atom {k m : ℕ} (hkm : k ≤ m)
    {u : Finset (RawLamToken α)}
    (hFun : ∀ s ⊆ lamFunFinset u,
      LamConN A k (lamInputUnion s) → LamConN A k (lamOutputUnion s))
    {s : Finset (List (RawLamToken α) × List (RawLamToken α))}
    (hs : s ⊆ lamFunFinset u)
    (hIn : LamConN A m (lamInputUnion s))
    (hF : lamFunFinset (lamInputUnion s) = ∅) :
    LamConN A m (lamOutputUnion s) := by sorry
