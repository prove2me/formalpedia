-- Prove2me | Theorems.hex_bd.hex_bf.Thm_Kyprianou_Ch05_discountedHitPayoffHorizonBoundV1
-- name    : Kyprianou.Ch05.discountedHitPayoffHorizonBoundV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T23:37:51.65554+00:00
-- url     : https://prove2.me/theorems/bdbf8013-9866-4494-8d04-eb9cd788a2e3
-- title:
--   Discounted hitting payoff bounded by finite horizon hit probability
-- statement:
--   A discounted hitting payoff is at most the indicator of any measurable event covering hits by T plus the deterministic discount exp(-T). Integrate the pointwise bound.
-- source:
--   Bretagnolle (1971), Theorem 3; positive-time discounted hitting argument

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
open MeasureTheory Filter Set Function Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.discountedHitPayoffHorizonBoundV1
    {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (x : ℝ) (T : ℝ≥0)
    (A : Set Ω) (hA : MeasurableSet A)
    (hcover : ∀ᵐ ω ∂P, ∀ t ∈ Icc (0 : ℝ≥0) T, X t ω = x → ω ∈ A) :
    (∫⁻ ω, ⨆ t : Ioi (0 : ℝ≥0),
        if X t ω = x then ENNReal.ofReal (Real.exp (-((t : ℝ≥0) : ℝ))) else 0 ∂P)
      ≤ P A + ENNReal.ofReal (Real.exp (-(T : ℝ))) := by sorry
