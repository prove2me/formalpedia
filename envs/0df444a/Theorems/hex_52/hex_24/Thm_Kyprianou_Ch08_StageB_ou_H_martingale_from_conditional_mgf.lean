-- Prove2me | Theorems.hex_52.hex_24.Thm_Kyprianou_Ch08_StageB_ou_H_martingale_from_conditional_mgf
-- name    : Kyprianou.Ch08.StageB.ou_H_martingale_from_conditional_mgf
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:56:40.739119+00:00
-- url     : https://prove2.me/theorems/5224d953-d80f-5989-80f8-fb35c019ef48
-- title:
--   Discounted OU H martingale from conditional transition moments
-- statement:
--   For an adapted real process with the OU eventwise transition moment identity and integrable joint Mellin kernels at all deterministic times, its H transform discounted at mean reversion times the Mellin exponent is a continuous-time martingale.
-- source:
--   Kyprianou, Introductory Lectures on Fluctuations of Lévy Processes (2006), Chapter 8, Theorem 8.12 (zero-discount supporting result).

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Martingale.Basic

open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.ou_H_martingale_from_conditional_mgf {Ω : Type} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (Y : ℝ≥0 → Ω → ℝ)
    (hY : ∀ t, @Measurable Ω ℝ (F t) inferInstance (Y t))
    (A : ℝ → ℝ) (hA : Measurable A) (r ν : ℝ)
    (hJoint : ∀ t, Integrable (fun p : Ω × ℝ =>
      Real.exp (p.2 * Y t p.1 - A p.2) * p.2 ^ (ν-1))
        (P.prod (volume.restrict (Ioi (0 : ℝ)))))
    (hCond : ∀ (s t : ℝ≥0), s ≤ t →
      ∀ (B : Set Ω), @MeasurableSet Ω (F s) B →
      ∀ v : ℝ, 0 < v →
        let c := Real.exp (-r*((t:ℝ)-(s:ℝ)))
        (∫ w in B, Real.exp (v*Y t w) ∂P) =
          Real.exp (A v-A (c*v)) * ∫ w in B, Real.exp ((c*v)*Y s w) ∂P) :
    Martingale (fun (t : ℝ≥0) w => Real.exp (-(r*ν)*(t:ℝ)) *
      (∫ v in Ioi (0 : ℝ), Real.exp (v*Y t w-A v)*v^(ν-1) ∂volume)) F P := by sorry
