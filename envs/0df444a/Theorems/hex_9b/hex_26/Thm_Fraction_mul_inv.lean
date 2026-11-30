-- Prove2me | Theorems.hex_9b.hex_26.Thm_Fraction_mul_inv
-- name    : Fraction.mul_inv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:08:35.671832+00:00
-- url     : https://prove2.me/theorems/9b26bd49-b749-508a-b277-16517d843614
-- title:
--   Fraction: mul inv
-- statement:
--   For any `i n : ℕ` with `0 < i ≤ n`, we have that `i/n * 1/i` = `1/n` as members of `I`.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/fraction.lean#L52-L59
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/fraction.lean#L52-L59

import Mathlib.Topology.Connected.PathConnected
import Mathlib.Tactic
import Definitions.hex_67.hex_3b.Def_Lean4_fraction
set_option autoImplicit true
open scoped unitInterval
noncomputable section
open Fraction

theorem Fraction.mul_inv {i n : ℕ} (i_pos : 0 < i) (hi_n : i ≤ n) :
    (Fraction (lt_of_lt_of_le i_pos hi_n) hi_n) * (ofPos i_pos) = (ofPos (lt_of_lt_of_le i_pos hi_n)) := by sorry
