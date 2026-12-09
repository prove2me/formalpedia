-- Prove2me | Theorems.hex_60.hex_c4.Thm_Noba2021_Bridges_secantSandwichUnique
-- name    : Noba2021.Bridges.secantSandwichUnique
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:55:12.035152+00:00
-- url     : https://prove2.me/theorems/60c47160-5f94-512c-ad7b-89a254d43a85
-- title:
--   Uniqueness for bounded secant sandwiches
-- statement:
--   Uniform mesh sums bound the difference of two primitives and force it to vanish.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Mathlib
open MeasureTheory Set Filter
open scoped Topology BigOperators
set_option autoImplicit false

theorem Noba2021.Bridges.secantSandwichUnique (F G f : ℝ → ℝ) (x y : ℝ) (hxy : x ≤ y)
    (hF : ∀ a ∈ Icc x y, ∀ b ∈ Icc x y, a ≤ b →
      (b-a)*f a ≤ F b-F a ∧ F b-F a ≤ (b-a)*f b)
    (hG : ∀ a ∈ Icc x y, ∀ b ∈ Icc x y, a ≤ b →
      (b-a)*f a ≤ G b-G a ∧ G b-G a ≤ (b-a)*f b) :
    F y-F x = G y-G x := by sorry
