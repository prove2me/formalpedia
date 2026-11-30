-- Prove2me | Theorems.hex_b2.hex_f9.Thm_Fraction_lt_one_of_lt
-- name    : Fraction.lt_one_of_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:07:56.497385+00:00
-- url     : https://prove2.me/theorems/b2f9914d-bf3a-5e79-a10b-7c5894f00fcd
-- title:
--   Fraction: lt one of lt
-- statement:
--   For any `n i : ℕ` with `0 ≤ i < n`, we have that `i/n < 1`.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/fraction.lean#L70-L71
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/fraction.lean#L70-L71

import Mathlib.Topology.Connected.PathConnected
import Mathlib.Tactic
import Definitions.hex_67.hex_3b.Def_Lean4_fraction
set_option autoImplicit true
open scoped unitInterval
noncomputable section
open Fraction

theorem Fraction.lt_one_of_lt {n i : ℕ} (hi : 0 ≤ i) (hn : i < n) : Fraction (lt_of_le_of_lt hi hn) (le_of_lt hn) < 1 := by sorry
