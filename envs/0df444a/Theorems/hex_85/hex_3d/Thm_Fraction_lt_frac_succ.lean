-- Prove2me | Theorems.hex_85.hex_3d.Thm_Fraction_lt_frac_succ
-- name    : Fraction.lt_frac_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:08:42.866383+00:00
-- url     : https://prove2.me/theorems/853da8b0-519d-51ec-8b3d-747c9f246f7a
-- title:
--   Fraction: lt frac succ
-- statement:
--   The Fraction construction uses the lt frac succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/fraction.lean#L86-L93
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/fraction.lean#L86-L93

import Mathlib.Topology.Connected.PathConnected
import Mathlib.Tactic
import Definitions.hex_67.hex_3b.Def_Lean4_fraction
set_option autoImplicit true
open scoped unitInterval
noncomputable section
open Fraction

theorem Fraction.lt_frac_succ {n m : ℕ} (hn : m < n) :
    Fraction (lt_of_le_of_lt (Nat.zero_le m) hn) (le_of_lt hn) <
    Fraction (lt_of_le_of_lt (Nat.zero_le m) hn) (Nat.succ_le_of_lt hn) := by sorry
