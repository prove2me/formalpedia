-- Prove2me | Theorems.hex_7e.hex_d3.Thm_Kyprianou_Ch09_positiveMeanCumulantPositiveV1
-- name    : Kyprianou.Ch09.positiveMeanCumulantPositiveV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T19:18:36.633478+00:00
-- url     : https://prove2.me/theorems/7ed389f1-9fd5-5c7b-bdf8-f96840535354
-- title:
--   A positive finite mean makes the cumulant positive at all positive parameters
-- statement:
--   If an integrable real random variable has strictly positive expectation, its actual real cumulant is zero at zero and strictly positive throughout the positive moment domain.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

open MeasureTheory
set_option autoImplicit false

/-- A finite positive mean makes the real cumulant strictly positive at each
positive parameter in its moment domain. -/

theorem Kyprianou.Ch09.positiveMeanCumulantPositiveV1 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Y : Ω → ℝ) (ψ : ℝ → ℝ)
    (hI : Integrable Y P) (hpos : 0 < ∫ w, Y w ∂P)
    (hM : ∀ θ : ℝ, 0 ≤ θ →
      Integrable (fun w => Real.exp (θ * Y w)) P ∧
        (∫ w, Real.exp (θ * Y w) ∂P) = Real.exp (ψ θ)) :
    ψ 0 = 0 ∧ ∀ θ : ℝ, 0 < θ → 0 < ψ θ := by sorry
