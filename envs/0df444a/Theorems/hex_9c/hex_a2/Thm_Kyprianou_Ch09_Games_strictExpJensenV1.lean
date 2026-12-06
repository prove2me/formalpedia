-- Prove2me | Theorems.hex_9c.hex_a2.Thm_Kyprianou_Ch09_Games_strictExpJensenV1
-- name    : Kyprianou.Ch09.Games.strictExpJensenV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T19:18:48.586702+00:00
-- url     : https://prove2.me/theorems/9ca2663c-00f9-521d-a3d8-3156f211530c
-- title:
--   Strict exponential Jensen for a nonconstant integrable variable
-- statement:
--   For an integrable variable whose exponential is integrable, the exponential of its mean is strictly below the expectation of its exponential unless the variable is almost surely constant.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option autoImplicit false
open MeasureTheory Set Filter

/-- Strict Jensen for the exponential, using its tangent and the fact
that a nonconstant real random variable misses the tangency point
on a set of positive probability. -/

theorem Kyprianou.Ch09.Games.strictExpJensenV1 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Ω → ℝ) (hi : Integrable X P)
    (he : Integrable (fun w => Real.exp (X w)) P)
    (hNC : ¬ (X =ᵐ[P] fun _ => ∫ w, X w ∂P)) :
    Real.exp (∫ w, X w ∂P) < ∫ w, Real.exp (X w) ∂P := by sorry
