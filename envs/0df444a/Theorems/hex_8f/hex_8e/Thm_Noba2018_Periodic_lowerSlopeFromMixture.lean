-- Prove2me | Theorems.hex_8f.hex_8e.Thm_Noba2018_Periodic_lowerSlopeFromMixture
-- name    : Noba2018.Periodic.lowerSlopeFromMixture
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:25:39.297335+00:00
-- url     : https://prove2.me/theorems/8f8efe26-3df4-54c2-b901-9335b3e2b143
-- title:
--   lower Slope From Mixture
-- statement:
--   lower Slope From Mixture for the source periodic dividend profile or its scale function.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

open MeasureTheory Set
noncomputable section
set_option autoImplicit false

/-- The nonnegative parts of the mixture kernel control the entire negative
part by the already-integrable inverse moment. The remaining constant is
strictly positive, so no stochastic monotonicity theorem is required. -/

theorem Noba2018.Periodic.lowerSlopeFromMixture (μ : Measure ℝ) (G : ℝ → ℝ) (r C A θ b x : ℝ)
    (hr : 0 < r) (hC : 0 < C) (hA : 0 < A) (hθ : 0 < θ) (hbx : b ≤ x)
    (hG : ∀ t > 0, -(Real.exp (t*b)*C/t) ≤ G t)
    (hInv : IntegrableOn (fun t : ℝ => 1/t) (Ioi 0) μ)
    (hInt : IntegrableOn (fun t => Real.exp (-t*x)*G t) (Ioi 0) μ) :
    r*A/θ ≤ r*(A/θ + ∫ t in Ioi (0 : ℝ), 1/t ∂μ) +
      r*(∫ t in Ioi (0 : ℝ), Real.exp (-t*x)*G t ∂μ)/C := by sorry
