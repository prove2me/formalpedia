-- Prove2me | Theorems.hex_a6.hex_25.Thm_UpperTheory_gaussian_fourier_conj_power
-- name    : UpperTheory.gaussian_fourier_conj_power
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:23:17.794654+00:00
-- url     : https://prove2.me/theorems/a625e388-3931-47a8-8c54-c5af088495c8
-- title:
--   Upper Theory: gaussian fourier conj power
-- statement:
--   The Upper Theory construction uses the gaussian fourier conj power property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/GaussianFourierConjPower.lean#L108-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/GaussianFourierConjPower.lean#L108-L137

import Mathlib
import Definitions.hex_d1.hex_f2.Def_Development_AutomorphicArithmetic_DivisorFrames_GaussianFourierConjPower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory

theorem UpperTheory.gaussian_fourier_conj_power :
    ∀ (k : ℕ) (y : ℂ), ∫ s : ℂ, (starRingEnd ℂ s) ^ k * Complex.exp (-(Real.pi : ℂ) * (‖s‖ : ℂ) ^ 2) *
          Complex.exp (-(2 * Real.pi * Complex.I) * (((s * y).re : ℝ) : ℂ)) =
        (-Complex.I * y) ^ k * Complex.exp (-(Real.pi : ℂ) * (‖y‖ : ℂ) ^ 2) := by sorry
