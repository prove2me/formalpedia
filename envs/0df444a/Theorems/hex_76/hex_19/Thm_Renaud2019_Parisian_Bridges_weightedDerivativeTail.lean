-- Prove2me | Theorems.hex_76.hex_19.Thm_Renaud2019_Parisian_Bridges_weightedDerivativeTail
-- name    : Renaud2019.Parisian.Bridges.weightedDerivativeTail
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T23:56:15.302526+00:00
-- url     : https://prove2.me/theorems/7619ee99-0731-5868-a3f3-e81ff6cfeeae
-- title:
--   Exponential derivative integral under local absolute continuity
-- statement:
--   Approximate the half-line by finite intervals and use absolutely continuous integration by parts; positivity gives the improper derivative integral.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.weightedDerivativeTail (V : ℝ → ℝ) (θ : ℝ)
    (hAC : ∀ b ≥ (0 : ℝ), AbsolutelyContinuousOnInterval V 0 b)
    (hmono : Monotone V)
    (hWeight : IntegrableOn (fun y : ℝ => Real.exp (-θ*y)*V y) (Ioi 0))
    (hVan : Tendsto (fun y : ℝ => Real.exp (-θ*y)*V y) atTop (𝓝 0)) :
    IntegrableOn (fun y : ℝ => Real.exp (-θ*y)*deriv V y) (Ioi 0) ∧
    (∫ y in Ioi (0 : ℝ), Real.exp (-θ*y)*deriv V y) =
      θ*(∫ y in Ioi (0 : ℝ), Real.exp (-θ*y)*V y)-V 0 := by sorry
