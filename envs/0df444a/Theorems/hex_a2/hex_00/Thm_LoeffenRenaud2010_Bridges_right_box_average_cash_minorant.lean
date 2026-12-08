-- Prove2me | Theorems.hex_a2.hex_00.Thm_LoeffenRenaud2010_Bridges_right_box_average_cash_minorant
-- name    : LoeffenRenaud2010.Bridges.right_box_average_cash_minorant
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T13:57:24.354084+00:00
-- url     : https://prove2.me/theorems/a200dab2-767c-5a03-9608-37aa5c1f05da
-- title:
--   Right box averaging preserves dividend contact and dominates the original candidate
-- statement:
--   Integrate the monotonicity and unit dividend contact inequalities on a positive shift interval.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith

open MeasureTheory Set
open scoped Interval
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.right_box_average_cash_minorant (v : ℝ → ℝ) (S K : ℝ) (e : ℝ) (he : 0 < e)
    (hI : ∀ a b, IntervalIntegrable v volume a b)
    (hM : Monotone v) (hA : ∀ z, S+K*z ≤ v z)
    (hCash : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b-a ≤ v b-v a) :
    let B := fun x => (∫ t in (x+e)..(x+2*e), v t)/e
    (∀ x, v x ≤ B x) ∧ (∀ x, S+K*x ≤ B x) ∧
      (∀ a b : ℝ, 0 ≤ a → a ≤ b → b-a ≤ B b-B a) := by
  sorry
