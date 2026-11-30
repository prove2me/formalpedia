-- Prove2me | Theorems.hex_a5.hex_ed.Thm_Kyprianou_Ch05_discountedHitPayoffZeroImpliesNullV1
-- name    : Kyprianou.Ch05.discountedHitPayoffZeroImpliesNullV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T23:37:47.413566+00:00
-- url     : https://prove2.me/theorems/a5edc36c-cf1c-55b3-955c-d98e95ef42af
-- title:
--   Zero discounted hitting payoff implies null hitting event
-- statement:
--   A measurable nonnegative discounted hitting payoff with zero expectation vanishes almost surely. Every actual positive-time hit supplies a strictly positive summand.
-- source:
--   Bretagnolle (1971), Theorem 3; positive-time discounted hitting argument

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
open MeasureTheory Filter Set Function Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.discountedHitPayoffZeroImpliesNullV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) (x : ℝ)
    (hm : AEMeasurable (fun ω => ⨆ t : Ioi (0 : ℝ≥0),
        if X t ω = x then ENNReal.ofReal (Real.exp (-((t : ℝ≥0) : ℝ))) else 0) P)
    (hz : (∫⁻ ω, ⨆ t : Ioi (0 : ℝ≥0),
        if X t ω = x then ENNReal.ofReal (Real.exp (-((t : ℝ≥0) : ℝ))) else 0 ∂P) = 0) :
    P {ω | ∃ t : ℝ≥0, 0 < t ∧ X t ω = x} = 0 := by sorry
