-- Prove2me | Theorems.hex_a8.hex_b1.Thm_Noba2021_Bridges_monotoneSecantIntegral
-- name    : Noba2021.Bridges.monotoneSecantIntegral
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:59:25.730605+00:00
-- url     : https://prove2.me/theorems/a8b17b07-4e1a-5b01-9798-0e5b459b29d2
-- title:
--   Recover a monotone secant integral
-- statement:
--   Compare the bounded secant slopes with the interval integral primitive.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Theorems.hex_60.hex_c4.Thm_Noba2021_Bridges_secantSandwichUnique
import Mathlib
open MeasureTheory Set Filter
set_option autoImplicit false

theorem Noba2021.Bridges.monotoneSecantIntegral (F f : ℝ → ℝ) (x y : ℝ) (hxy : x ≤ y) (hf : Monotone f)
    (hF : ∀ a ∈ Icc x y, ∀ b ∈ Icc x y, a ≤ b →
      (b-a)*f a ≤ F b-F a ∧ F b-F a ≤ (b-a)*f b) :
    F y-F x = ∫ u in x..y, f u := by sorry
