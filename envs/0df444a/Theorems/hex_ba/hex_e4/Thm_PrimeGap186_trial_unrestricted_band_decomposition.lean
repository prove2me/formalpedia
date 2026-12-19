-- Prove2me | Theorems.hex_ba.hex_e4.Thm_PrimeGap186_trial_unrestricted_band_decomposition
-- name    : PrimeGap186.trial_unrestricted_band_decomposition
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T12:36:38.460981+00:00
-- url     : https://prove2.me/theorems/bae42cd4-8343-568b-a38d-c3a31f908ef5
-- title:
--   Splitting one dyadic coordinate before the trial cutoff event
-- statement:
--   Before imposing any additional cutoff event, the physical measure is the convolution of the Poisson law of a chosen dyadic coordinate with a measure supported on configurations of zero mass in that band. The background absorbs the physical normalization.
-- source:
--   Single-band insertion subgoal, Input 3 for the bounded prime gap 186 mission. https://prove2.me/theorems/0a0a6d2b-57e3-5ea4-a661-e4d99801f56c . Definitions adapted from OpenAI/PrimeGaps186.

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory
open scoped ENNReal

namespace PrimeGap186

theorem trial_unrestricted_band_decomposition : ∀ n : ℕ,
    let lo := (1/2:ℝ)^(n+1)
    let hi := (1/2:ℝ)^n
    ∃ B : Measure (FiniteMeasure ℝ),
      (∀ᵐ (b : FiniteMeasure ℝ) ∂B, (b : Measure ℝ) (Set.Ioc lo hi) = 0) ∧
      ∀ g : FiniteMeasure ℝ → ℝ≥0∞, Measurable g →
        (∫⁻ a, g a ∂trialPhysicalMeasure) = ∫⁻ b, ∫⁻ a, g (a + b)
          ∂finitePoissonLaw (cappedDyadicIntensity (trialLargestCap : ℝ) (-((n:ℤ)+1))) ∂B := by sorry

end PrimeGap186
