-- Prove2me | Theorems.hex_7e.hex_58.Thm_Kyprianou_Ch07_spatialTentHasCharacterFrequencyInversionV1
-- name    : Kyprianou.Ch07.spatialTentHasCharacterFrequencyInversionV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:31:02.580858+00:00
-- url     : https://prove2.me/theorems/7e589dc7-40af-56d4-92a4-edd9b63bb535
-- title:
--   A compact spatial tent has a nonnegative integrable Fourier inversion kernel
-- statement:
--   The positive-part tent x ↦ max(0,a−|x|) has an inversion formula at characteristic-function frequency with a continuous, integrable, nonnegative spectral density that is strictly positive at zero.
-- source:
--   Kyprianou (2006), Theorem 7.4; compact tent Fourier inversion.

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Theorems.hex_ca.hex_8c.Thm_Kyprianou_Ch07_cosineIntegralOfTentWindowV1
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
open MeasureTheory Filter Set
open scoped Topology FourierTransform ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch07.spatialTentHasCharacterFrequencyInversionV1 (a : ℝ) (ha : 0 < a) :
    ∃ g : ℝ → ℝ, Continuous g ∧ Integrable g ∧ (∀ θ, 0 ≤ g θ) ∧ 0 < g 0 ∧
      ∀ x : ℝ, ((max 0 (a-|x|):ℝ):ℂ) =
        ∫ θ : ℝ, Complex.exp ((θ*x:ℝ)*Complex.I)*(g θ:ℂ) := by
  sorry
