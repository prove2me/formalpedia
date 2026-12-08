-- Prove2me | Theorems.hex_4f.hex_3a.Thm_Noba2018_Periodic_shiftedMixtureFubini
-- name    : Noba2018.Periodic.shiftedMixtureFubini
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:56:13.169479+00:00
-- url     : https://prove2.me/theorems/4f3a5ac5-5b28-55f7-be11-eab4a68f1f17
-- title:
--   shifted Mixture Fubini
-- statement:
--   shifted Mixture Fubini for the source periodic dividend profile or its scale function.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring

open MeasureTheory Set
noncomputable section
set_option autoImplicit false

/-- On 0 ≤ u ≤ b ≤ x, the positive-frequency kernel exp(-t(x-u))
is bounded by one. The convolution interchange holds even with an
integrable but unbounded function D at the left endpoint. -/

theorem Noba2018.Periodic.shiftedMixtureFubini (μ : Measure ℝ) [IsFiniteMeasure μ] (D : ℝ → ℝ)
    (hD : Measurable D) (b x : ℝ) (hb : 0 ≤ b) (hbx : b ≤ x)
    (hI : IntervalIntegrable D volume 0 b) :
    IntegrableOn (fun t => Real.exp (-t*x)*
      (∫ u in (0 : ℝ)..b, Real.exp (u*t)*D u)) (Ioi 0) μ ∧
    ((∫ u in (0 : ℝ)..b, D u*(∫ t in Ioi (0 : ℝ), Real.exp (-(x-u)*t) ∂μ)) =
      (∫ t in Ioi (0 : ℝ), Real.exp (-t*x)*
        (∫ u in (0 : ℝ)..b, Real.exp (u*t)*D u) ∂μ)) ∧
    IntervalIntegrable (fun u => D u*(∫ t in Ioi (0 : ℝ), Real.exp (-(x-u)*t) ∂μ))
      volume 0 b := by sorry
