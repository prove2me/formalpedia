-- Prove2me | Theorems.hex_b4.hex_d2.Thm_Renaud2019_Parisian_Bridges_shiftedWeightedAbsoluteContinuous
-- name    : Renaud2019.Parisian.Bridges.shiftedWeightedAbsoluteContinuous
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:48:07.715487+00:00
-- url     : https://prove2.me/theorems/b4d2ba13-7857-561f-8808-1e0f27b41ea4
-- title:
--   Weighted positive-translate derivative transform for locally absolutely continuous scales
-- statement:
--   Translation preserves exponential integrability. A unit window bounds the weighted tail by an exponentially weighted integral tail; integrate by parts for the locally absolutely continuous scale.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Theorems.hex_76.hex_19.Thm_Renaud2019_Parisian_Bridges_weightedDerivativeTail
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.shiftedWeightedAbsoluteContinuous (W : ℝ → ℝ) (θ : ℝ) (hθ : 0 ≤ θ)
    (hN : ∀ x ≥ (0 : ℝ), 0 ≤ W x) (hm : Monotone W)
    (hI : IntegrableOn (fun y : ℝ => Real.exp (-θ*y)*W y) (Ioi 0))
    (hAC : ∀ x ≥ (0 : ℝ), ∀ b ≥ (0 : ℝ), AbsolutelyContinuousOnInterval (fun y => W (x+y)) 0 b) :
    ∀ x ≥ 0, IntegrableOn (fun y : ℝ => Real.exp (-θ*y)*deriv W (x+y)) (Ioi 0) ∧
      (∫ y in Ioi (0 : ℝ), Real.exp (-θ*y)*deriv W (x+y)) =
      θ*(∫ y in Ioi (0 : ℝ), Real.exp (-θ*y)*W (x+y))-W x := by sorry
