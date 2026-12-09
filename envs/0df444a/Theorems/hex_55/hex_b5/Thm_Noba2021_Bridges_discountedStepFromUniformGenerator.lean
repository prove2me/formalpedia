-- Prove2me | Theorems.hex_55.hex_b5.Thm_Noba2021_Bridges_discountedStepFromUniformGenerator
-- name    : Noba2021.Bridges.discountedStepFromUniformGenerator
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:46:48.883766+00:00
-- url     : https://prove2.me/theorems/55b520a3-53d6-51c1-b60e-c713a2be72fe
-- title:
--   Uniform infinitesimal generator bound gives a discounted one-step inequality
-- statement:
--   Absorb the discount linearization error using the payoff lower bound on nonnegative reserves.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory Set Filter
set_option autoImplicit false

theorem Noba2021.Bridges.discountedStepFromUniformGenerator (T w : ℝ → ℝ) (q δ e C : ℝ) (hq : 0 ≤ q) (hδ : 0 ≤ δ)
    (he : 0 ≤ e) (hC : 0 ≤ C) (hmin : ∀ x ≥ 0, -C ≤ w x)
    (hApprox : ∀ x ≥ 0, T x-w x ≤ δ*(q*w x+e)) :
    let E := δ*e + C*(Real.exp (q*δ)-(1+q*δ))
    0 ≤ E ∧ ∀ x ≥ 0, T x ≤ Real.exp (q*δ)*(w x+E) := by sorry
