-- Prove2me | Theorems.hex_d5.hex_63.Thm_Fraction_eq_one
-- name    : Fraction.eq_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:08:35.132143+00:00
-- url     : https://prove2.me/theorems/d563dfa8-9858-5ba3-b7b9-c2db166be16b
-- title:
--   Fraction: eq one
-- statement:
--   For any postive `n : ℕ`, we have that `n/n = n`.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/fraction.lean#L43-L47
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/fraction.lean#L43-L47

import Mathlib.Topology.Connected.PathConnected
import Mathlib.Tactic
import Definitions.hex_67.hex_3b.Def_Lean4_fraction
set_option autoImplicit true
open scoped unitInterval
noncomputable section
open Fraction

theorem Fraction.eq_one {n : ℕ} (n_pos : 0 < n) : Fraction n_pos (le_refl n) = 1 := by sorry
