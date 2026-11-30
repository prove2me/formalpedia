-- Prove2me | Theorems.hex_c9.hex_d2.Thm_Complex_norm_ascPochhammer_eval_le
-- name    : Complex.norm_ascPochhammer_eval_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:04:45.432854+00:00
-- url     : https://prove2.me/theorems/c9d22fca-bd62-51ba-94bb-4c7347b5ed8a
-- title:
--   Complex: norm asc Pochhammer eval le
-- statement:
--   An ascending Pochhammer symbol is bounded by a power of a uniform bound on the argument.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/Estimates.lean#L35-L54
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/Estimates.lean#L35-L54

module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Definitions.hex_6a.hex_9e.Def_Pochhammer_Estimates
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex

theorem Complex.norm_ascPochhammer_eval_le (a : ℂ) (k : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (ha : ‖a‖ ≤ B) :
    ‖(ascPochhammer ℂ k).eval a‖ ≤ (B + k) ^ k := by sorry
