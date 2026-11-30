-- Prove2me | Theorems.hex_54.hex_7d.Thm_Fraction_ofPos_lt_one
-- name    : Fraction.ofPos_lt_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:08:39.983631+00:00
-- url     : https://prove2.me/theorems/547d963b-00fc-5d6d-b26c-30c5fea1f8c3
-- title:
--   Fraction: of Pos lt one
-- statement:
--   The Fraction construction uses the of Pos lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/fraction.lean#L81-L81
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/fraction.lean#L81-L81

import Mathlib.Topology.Connected.PathConnected
import Mathlib.Tactic
import Definitions.hex_67.hex_3b.Def_Lean4_fraction
set_option autoImplicit true
open scoped unitInterval
noncomputable section
open Fraction

theorem Fraction.ofPos_lt_one {n : ℕ} (hn : 1 < n) : ofPos (lt_trans zero_lt_one hn) < 1 := by sorry
