-- Prove2me | Theorems.hex_71.hex_00.Thm_Kyprianou_Ch08_StageB_negative_support_real_mgf_analytic
-- name    : Kyprianou.Ch08.StageB.negative_support_real_mgf_analytic
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:37:44.055138+00:00
-- url     : https://prove2.me/theorems/7100a5b5-881f-5b0c-a83a-e3a9b5890797
-- title:
--   Positive-tilt analyticity of the transform on negative support
-- statement:
--   Under a finite measure, the moment-generating function of an almost surely nonpositive real random variable is real analytic at every positive tilt.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.Probability.Moments.MGFAnalytic

set_option autoImplicit false
open Set Filter Topology ProbabilityTheory MeasureTheory

/-- The moment-generating function of a nonpositive random variable on
    a finite measure is real analytic at every strictly positive tilt. -/

theorem Kyprianou.Ch08.StageB.negative_support_real_mgf_analytic {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (f : Ω → ℝ) (hm : AEMeasurable f μ) (hNeg : f ≤ᵐ[μ] 0) :
    AnalyticOnNhd ℝ (fun c => ∫ w, Real.exp (c*f w) ∂μ) (Ioi 0) := by sorry
