-- Prove2me | Theorems.hex_b3.hex_43.Thm_Noba2021_Bridges_markConvolutionAbsoluteMoment
-- name    : Noba2021.Bridges.markConvolutionAbsoluteMoment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T17:16:38.255687+00:00
-- url     : https://prove2.me/theorems/b343027f-658d-5829-a636-4c88ebc44cc7
-- title:
--   Linear first absolute moment for convolution powers of a mark law
-- statement:
--   The first moment of a sum of independent marks is bounded by the sum of first absolute moments. This gives integrability and a linear count bound for Lipschitz payoffs.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.markConvolutionAbsoluteMoment (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun z : ℝ => z) μ) :
    let W : ℕ → Measure ℝ := fun n => Nat.rec (Measure.dirac 0) (fun _ m => m∗μ) n
    ∀ n : ℕ, IsProbabilityMeasure (W n) ∧ Integrable (fun z : ℝ => z) (W n) ∧
      (∫ z, |z| ∂W n)≤(n:ℝ)*(∫ z, |z| ∂μ) := by sorry
