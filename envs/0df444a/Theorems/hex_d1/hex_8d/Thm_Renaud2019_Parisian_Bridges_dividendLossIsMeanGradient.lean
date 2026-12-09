-- Prove2me | Theorems.hex_d1.hex_8d.Thm_Renaud2019_Parisian_Bridges_dividendLossIsMeanGradient
-- name    : Renaud2019.Parisian.Bridges.dividendLossIsMeanGradient
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:55:39.519147+00:00
-- url     : https://prove2.me/theorems/d18d8448-b5df-5664-a1c5-7fbb119c0ff9
-- title:
--   Payment loss is dividend times its mean marginal value
-- statement:
--   Use the fundamental theorem of calculus along the linear interpolation between the pre- and post-payment reserve.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Ring

open MeasureTheory Set intervalIntegral
open scoped Topology
set_option autoImplicit false
noncomputable section

theorem Renaud2019.Parisian.Bridges.dividendLossIsMeanGradient (f d : ℝ → ℝ) (hd : Continuous d)
    (hf : ∀ x, HasDerivAt f (d x) x)
    (z a b : ℝ) :
    f (z-a)-f (z-b) =
      (b-a)* (∫ u in Ioo (0:ℝ) 1, d (z-((1-u)*a+u*b))) := by sorry
