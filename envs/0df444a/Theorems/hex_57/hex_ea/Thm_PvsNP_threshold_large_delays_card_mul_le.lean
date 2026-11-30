-- Prove2me | Theorems.hex_57.hex_ea.Thm_PvsNP_threshold_large_delays_card_mul_le
-- name    : PvsNP.threshold_large_delays_card_mul_le
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-28T00:45:12.328636+00:00
-- url     : https://prove2.me/theorems/57eaad18-7a3b-481b-b2c0-d5dff6e215bd
-- title:
--   Large scan delays under a fixed threshold shift are rare
-- statement:
--   Let a nonincreasing natural-valued cutoff be bounded above by a maximum. Take any consecutive interval of thresholds and add a fixed shift to each threshold. The number of cutoffs that decrease by at least a chosen delay, multiplied by that delay, is at most the shift times the maximum cutoff.
-- source:
--   Finite threshold averaging for a monotone prefix conflict profile.

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Monotone.Basic
import Lean.Elab.Tactic.Omega

set_option autoImplicit false

theorem PvsNP.threshold_large_delays_card_mul_le (cutoff : ℕ → ℕ) (decreasing : Antitone cutoff)
    (maximum first count shift large : ℕ) (bounded : ∀ threshold, cutoff threshold ≤ maximum) :
    let bad := (Finset.range count).filter fun i =>
      large ≤ cutoff (first + i) - cutoff (first + i + shift)
    bad.card * large ≤ shift * maximum := by sorry
