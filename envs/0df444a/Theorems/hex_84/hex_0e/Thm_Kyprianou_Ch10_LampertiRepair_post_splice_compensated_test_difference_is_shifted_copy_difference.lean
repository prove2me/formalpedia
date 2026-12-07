-- Prove2me | Theorems.hex_84.hex_0e.Thm_Kyprianou_Ch10_LampertiRepair_post_splice_compensated_test_difference_is_shifted_copy_difference
-- name    : Kyprianou.Ch10.LampertiRepair.post_splice_compensated_test_difference_is_shifted_copy_difference
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T08:56:41.594565+00:00
-- url     : https://prove2.me/theorems/840e7872-a296-5378-b070-923ae90cc4e5
-- title:
--   After the splice the compensated difference is exactly the shifted copy difference
-- statement:
--   Subtract the two primitives to remove the original segment, and translate the remaining time integral by the splice time.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Ring

open MeasureTheory Set
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.post_splice_compensated_test_difference_is_shifted_copy_difference (H D : ℝ → ℝ) (ψ a b l : ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hl : l < a)
    (hH : IntervalIntegrable H volume 0 a)
    (hH' : IntervalIntegrable H volume a b)
    (he : ∀ t > l, H t = D (t-l)) :
    (H b - ψ * (∫ t in (0:ℝ)..b,H t)) -
      (H a - ψ * (∫ t in (0:ℝ)..a,H t)) =
      D (b-l) - D (a-l) - ψ * (∫ t in a-l..b-l,D t) := by sorry
