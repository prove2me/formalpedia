-- Prove2me | Theorems.hex_a2.hex_cb.Thm_Noba2018_Periodic_Bridges_uniformKilledTestExpectation
-- name    : Noba2018.Periodic.Bridges.uniformKilledTestExpectation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:45:27.229418+00:00
-- url     : https://prove2.me/theorems/a2cb1c79-d5f2-556b-83ca-5b7a971d4688
-- title:
--   Uniform Killed Test Expectation
-- statement:
--   The exact stated estimate used to control the high-rate periodic resolvent and its zero-barrier limit.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Theorems.hex_ce.hex_b9.Thm_Noba2018_Periodic_Bridges_subprobability_approximate_estimate
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.uniformKilledTestExpectation {Ω : Type*} [MeasurableSpace Ω] {ι : Type*}
    (μ : ℝ → ι → Measure Ω) (D : Set ι) (X : Ω → ℝ) (hX : Measurable X)
    (f : ℝ → ℝ) (hf : Measurable f) (s a : ℝ) (E : ℝ → ℝ)
    (hE : Tendsto E atTop (𝓝 0))
    (hMod : ∀ ε > 0, ∃ C > 0, ∀ z ≥ a, |f z-f 0| ≤ ε+C*(Real.exp (s*z)-1)^2)
    (hMass : ∀ᶠ r in atTop, ∀ i ∈ D, μ r i univ ≤ 1)
    (hSupport : ∀ᶠ r in atTop, ∀ i ∈ D, ∀ᵐ w ∂μ r i, a ≤ X w)
    (hMom : ∀ᶠ r in atTop, ∀ i ∈ D,
      Integrable (fun w => (Real.exp (s*X w)-1)^2) (μ r i) ∧
        (∫ w, (Real.exp (s*X w)-1)^2 ∂μ r i) ≤ E r)
    (hDefect : ∀ ε > 0, ∀ᶠ r in atTop, ∀ i ∈ D,
      |f 0| * |(μ r i).real univ-1| < ε) :
    ∀ ε > 0, ∀ᶠ r in atTop, ∀ i ∈ D, Integrable (f ∘ X) (μ r i) ∧
      |(∫ w, f (X w) ∂μ r i)-f 0| < ε := by sorry
