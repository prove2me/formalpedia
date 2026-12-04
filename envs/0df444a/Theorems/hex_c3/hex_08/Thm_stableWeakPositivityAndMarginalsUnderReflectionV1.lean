-- Prove2me | Theorems.hex_c3.hex_08.Thm_stableWeakPositivityAndMarginalsUnderReflectionV1
-- name    : stableWeakPositivityAndMarginalsUnderReflectionV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T22:05:52.926632+00:00
-- url     : https://prove2.me/theorems/c308267d-53be-5c7b-a30d-34524540dcd0
-- title:
--   Strict signs and stable one-time laws under Lévy process reflection
-- statement:
--   If a real Lévy process obeys the positive-time stable one-dimensional scaling laws and its weakly positive probability is a fixed number rho strictly between zero and one, then its strictly positive probability is also rho. The reflected process is weakly positive with probability one minus rho and has the same stable marginal scaling exponent.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.4

import Theorems.hex_6a.hex_39.Thm_rogozinConstantPositivityPrecludesCompoundPoissonV1
import Theorems.hex_a5.hex_ee.Thm_Kyprianou_Ch06_Bridges_nonCompoundRealLevyFixedLevelAlmostEveryTimeV2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem stableWeakPositivityAndMarginalsUnderReflectionV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (α ρ : ℝ) (hX : IsRealLevyProcess P X)
    (hRho : 0 < ρ ∧ ρ < 1)
    (hStable : ∀ t : NNReal, 0 < t → ∀ B : Set ℝ, MeasurableSet B →
      P {w | X t w ∈ B} = P {w | ((t:ℝ)^(1/α))*X 1 w ∈ B})
    (hPos : ∀ t : NNReal, 0 < t → P {w | 0 ≤ X t w} = ENNReal.ofReal ρ) :
    (∀ t : NNReal, 0 < t → P {w | 0 < X t w} = ENNReal.ofReal ρ) ∧
    (∀ t : NNReal, 0 < t → P {w | 0 ≤ -X t w} = ENNReal.ofReal (1-ρ)) ∧
    (∀ t : NNReal, 0 < t → ∀ B : Set ℝ, MeasurableSet B →
      P {w | -X t w ∈ B} = P {w | ((t:ℝ)^(1/α))*(-X 1 w) ∈ B}) := by sorry
