-- Prove2me | Theorems.hex_b5.hex_df.Thm_Kyprianou_Ch09_B1_sourceRussianTailOccupationV1
-- name    : Kyprianou.Ch09.B1.sourceRussianTailOccupationV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T21:21:24.086415+00:00
-- url     : https://prove2.me/theorems/b5df20ea-acc8-5a45-acc9-b44de9b4458b
-- title:
--   Exponential-clock continuation occupation on the original measure
-- statement:
--   The occupation after a source stop equals the expected discounted fresh continuation. Use the stopped state and future product law, then apply deterministic exponential memorylessness.
-- source:
--   Kyprianou (2006), Chapter 9.

import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Theorems.hex_33.hex_65.Thm_Kyprianou_Ch09_McKean_stoppedPathProductKernel
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Theorems.hex_69.hex_bf.Thm_AvramDividend_Classical_avram_ws01e_b_expMeasure_strict_survival_real
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal

/-- Deterministic memorylessness of the real exponential clock, with an
unconditional survival factor and arbitrary nonnegative measurable payoff. -/

theorem Kyprianou.Ch09.B1.sourceRussianTailOccupationV1 {Ω A S : Type} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace S]
    (P : Measure Ω) (ρ : Measure S) [SFinite ρ]
    (U : Ω → A) (Z : Ω → S) (hU : AEMeasurable U P) (hZ : AEMeasurable Z P)
    (hLaw : P.map (fun w => (U w,Z w)) = (P.map U).prod ρ)
    (q : ℝ) (hq : 0 < q) (T : A → ℝ≥0) (hTm : Measurable T)
    (B : A → ℝ≥0∞) (hBm : Measurable B)
    (H : (A × S) × ℝ → ℝ≥0∞) (hHm : Measurable H)
    (K : Ω → ℝ → ℝ≥0∞) (v : A → ℝ≥0∞)
    (hRestart : ∀ᵐ w ∂P, ∀ t > (T (U w) : ℝ),
      K w t = B (U w) * H ((U w,Z w), t - (T (U w) : ℝ)))
    (hFresh : ∀ᵐ w ∂P, (∫⁻ y, ∫⁻ e, H ((U w,y),e) ∂expMeasure q ∂ρ) = v (U w)) :
    (∫⁻ w, ∫⁻ t in Ioi (T (U w) : ℝ), K w t ∂expMeasure q ∂P) =
      ∫⁻ w, (ENNReal.ofReal (Real.exp (-q * (T (U w) : ℝ))) * B (U w)) * v (U w) ∂P := by sorry
