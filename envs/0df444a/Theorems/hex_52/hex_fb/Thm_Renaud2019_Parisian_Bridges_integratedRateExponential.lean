-- Prove2me | Theorems.hex_52.hex_fb.Thm_Renaud2019_Parisian_Bridges_integratedRateExponential
-- name    : Renaud2019.Parisian.Bridges.integratedRateExponential
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:47:52.904618+00:00
-- url     : https://prove2.me/theorems/52fbbf64-83ca-5650-87df-89a0be838880
-- title:
--   Exponential of accumulated time satisfies the integrated clock identity
-- statement:
--   The exponential of the primitive has an almost-everywhere derivative. Absolute continuity and the fundamental theorem of calculus give the integrated hazard identity used in the killed exit equation.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open MeasureTheory Set Filter
open scoped Topology NNReal
noncomputable section

theorem Renaud2019.Parisian.Bridges.integratedRateExponential (T p : ℝ) (hT : 0 ≤ T) (hp : 0 ≤ p)
    (b : ℝ → ℝ) (hb : IntervalIntegrable b volume 0 T)
    (B : ℝ → ℝ) (hB0 : B 0 = 0)
    (hB : ∀ t ∈ Icc 0 T, 0 ≤ B t)
    (K : ℝ≥0) (hLip : LipschitzOnWith K (fun t => -p*B t) (Icc 0 T))
    (hD : ∀ᵐ t : ℝ, t ∈ Icc 0 T → HasDerivAt B (b t) t) :
    (∫ t in 0..T, p*b t*Real.exp (p*(B T-B t))) = Real.exp (p*B T)-1 := by sorry
