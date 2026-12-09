-- Prove2me | Theorems.hex_56.hex_79.Thm_Noba2021_Bridges_driftGaussianUniformStep
-- name    : Noba2021.Bridges.driftGaussianUniformStep
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:46:48.162601+00:00
-- url     : https://prove2.me/theorems/56797fda-3506-5ef7-8ce5-1c6b09589ac2
-- title:
--   Uniform drift and Gaussian short-time Taylor bound
-- statement:
--   A globally bounded third-order Taylor remainder and finite third absolute noise moment give the uniform weak expansion for deterministic drift plus a centered square-root-time increment.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false

theorem Noba2021.Bridges.driftGaussianUniformStep (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (w d e : ℝ → ℝ) (hw : Measurable w) (C E b : ℝ) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (he : ∀ x, |e x| ≤ E)
    (h1 : Integrable (fun z : ℝ => z) μ) (hc : ∫ z, z ∂μ = 0)
    (h2 : Integrable (fun z : ℝ => z^2) μ) (h3 : Integrable (fun z : ℝ => |z|^3) μ)
    (hT : ∀ x y, |w (x+y)-w x-d x*y-e x/2*y^2| ≤ C*|y|^3)
    (t : ℝ) (ht : 0 ≤ t) (x : ℝ) :
    |(∫ z, w (x+(b*t+Real.sqrt t*z)) ∂μ)-w x-
      t*(b*d x+e x/2*(∫ z, z^2 ∂μ))| ≤
      E/2*(b*t)^2 + 4*C*(|b*t|^3+(Real.sqrt t)^3*(∫ z, |z|^3 ∂μ)) := by sorry
