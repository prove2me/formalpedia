-- Prove2me | Theorems.hex_9a.hex_51.Thm_Noba2021_Bridges_taylorBoundsSmoothPayoff
-- name    : Noba2021.Bridges.taylorBoundsSmoothPayoff
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T17:18:51.175676+00:00
-- url     : https://prove2.me/theorems/9a515c6d-cc09-5358-bf41-ebf2749b1163
-- title:
--   Taylor bounds for smooth payoffs with uniformly bounded higher derivatives
-- statement:
--   First and second order Taylor remainders for a smooth real payoff with global second- and third-derivative bounds.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory Set Filter
set_option autoImplicit false

theorem Noba2021.Bridges.taylorBoundsSmoothPayoff (w : ℝ → ℝ) (hw : ContDiff ℝ 3 w) (C₂ C₃ : ℝ)
    (h₂ : 0 ≤ C₂) (h₃ : 0 ≤ C₃)
    (hb₂ : ∀ x, |iteratedDeriv 2 w x| ≤ 2*C₂)
    (hb₃ : ∀ x, |iteratedDeriv 3 w x| ≤ 6*C₃) :
    (∀ x z, |w (x+z)-w x-deriv w x*z| ≤ C₂*z^2) ∧
    (∀ x z, |w (x+z)-w x-deriv w x*z-iteratedDeriv 2 w x/2*z^2| ≤ C₃*|z|^3) := by sorry
