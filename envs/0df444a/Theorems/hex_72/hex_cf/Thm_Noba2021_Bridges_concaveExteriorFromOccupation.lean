-- Prove2me | Theorems.hex_72.hex_cf.Thm_Noba2021_Bridges_concaveExteriorFromOccupation
-- name    : Noba2021.Bridges.concaveExteriorFromOccupation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:37:26.086397+00:00
-- url     : https://prove2.me/theorems/72cf412c-e1ba-5022-be37-6ff9db8f6b8a
-- title:
--   Nonpositive concave exterior from restricted occupation inequalities
-- statement:
--   If the generator residual is nonnegative at the switching point and positive at a larger level, it is nonnegative throughout the intervening band and strictly positive on a terminal subband. The restricted discounted occupation there would contradict the value comparison.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.concaveExteriorFromOccupation (g : ℝ → ℝ) (a : ℝ) (hg : ConcaveOn ℝ (Ici a) g) (ha : 0 ≤ g a)
    (κ : ℝ → Measure ℝ)
    (hs : ∀ b > a, κ b (Icc a b)ᶜ = 0)
    (hp : ∀ b > a, 0 < κ b (Icc ((a+b)/2) b))
    (hI : ∀ b > a, Integrable g (κ b))
    (h : ∀ b > a, (∫ y, g y ∂κ b) ≤ 0) :
    ∀ x > a, g x ≤ 0 := by sorry
