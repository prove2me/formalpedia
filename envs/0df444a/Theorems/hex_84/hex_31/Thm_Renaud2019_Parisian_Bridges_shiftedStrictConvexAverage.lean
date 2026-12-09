-- Prove2me | Theorems.hex_84.hex_31.Thm_Renaud2019_Parisian_Bridges_shiftedStrictConvexAverage
-- name    : Renaud2019.Parisian.Bridges.shiftedStrictConvexAverage
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T23:55:55.627113+00:00
-- url     : https://prove2.me/theorems/8431c87a-ab74-5a1a-a8cd-21b135ff1422
-- title:
--   Shifted averages are strictly convex under tail monotonicity
-- statement:
--   Strict monotonicity of the integrand beyond the barrier gives strict weighted AM–GM on a positive-mass tail and strict ordering of translates to the right of that barrier.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.shiftedStrictConvexAverage (f : ℝ → ℝ) (ν : Measure ℝ) (c : ℝ)
    (hν : ∀ᵐ y ∂ν, 0 < y)
    (hmass : 0 < ν (Ioi (max 0 c)))
    (hf : ∀ x > 0, 0 < f x)
    (hlog : ConvexOn ℝ (Ioi 0) (fun x => Real.log (f x)))
    (hMono : StrictMonoOn f (Ioi c))
    (hI : ∀ x ≥ 0, Integrable (fun y => f (x+y)) ν) :
    StrictConvexOn ℝ (Ici 0) (fun x => ∫ y, f (x+y) ∂ν) ∧
    StrictMonoOn (fun x => ∫ y, f (x+y) ∂ν) (Ioi (max 0 c)) := by sorry
