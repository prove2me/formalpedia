-- Prove2me | Theorems.hex_84.hex_d5.Thm_nonnegativeBivariateExponentialMarginalsAdmitLevyTripletV1
-- name    : nonnegativeBivariateExponentialMarginalsAdmitLevyTripletV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:51:48.374697+00:00
-- url     : https://prove2.me/theorems/84d5bde7-3dff-5197-972d-aa62c7ad0c43
-- title:
--   Nonnegative bivariate Laplace semigroup marginals admit a genuine Lévy triplet
-- statement:
--   A joint family of nonnegative bivariate probability marginals whose Laplace transforms are exponential in time has nonnegative drifts and a joint Lévy jump measure, provided its diagonal exponent tends to zero at rate zero. No independence of the two coordinates is required.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.5(i)

import Mathlib
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Ultrafilter
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem nonnegativeBivariateExponentialMarginalsAdmitLevyTripletV1
    (P : ℝ → ProbabilityMeasure (NNReal × NNReal)) (k : ℝ → ℝ → ℝ)
    (hLap : ∀ t a b : ℝ, 0 < t → 0 ≤ a → 0 ≤ b →
      (∫ z : NNReal × NNReal, Real.exp (-a*(z.1:ℝ)-b*(z.2:ℝ)) ∂(P t : Measure _)) =
        Real.exp (-t*k a b))
    (hLim : Tendsto (fun a : ℝ => k a a) (nhdsWithin 0 (Ioi 0)) (𝓝 0)) :
    ∃ (dT dH : ℝ) (Pi : Measure (ℝ × ℝ)),
      0 ≤ dT ∧ 0 ≤ dH ∧ Pi ((Ici (0:ℝ)).prod (Ici (0:ℝ)))ᶜ = 0 ∧ Pi {(0,0)} = 0 ∧
        (∫⁻ z : ℝ × ℝ, ENNReal.ofReal (min (1:ℝ) (z.1+z.2)) ∂Pi) < ⊤ ∧
        ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
          k a b = dT*a + dH*b +
            ∫ z : ℝ × ℝ, (1-Real.exp (-a*z.1-b*z.2)) ∂Pi := by sorry
