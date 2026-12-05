-- Prove2me | Theorems.hex_51.hex_0a.Thm_Kyprianou_Ch08_StageB_tilted_deficit_derivative_first_moment_at_two
-- name    : Kyprianou.Ch08.StageB.tilted_deficit_derivative_first_moment_at_two
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:03:23.636957+00:00
-- url     : https://prove2.me/theorems/510ad53a-1738-5a18-9984-534bda3ab54d
-- title:
--   Derivative of the exponential deficit at tilt two
-- statement:
--   Let the exponential deficit integral over negative jump sizes agree near two with a linear drift term minus a differentiable exponent. If the deficit is integrable at two and the first moment at tilt one is finite, the first moment at tilt two is the drift minus the exponent derivative.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
open MeasureTheory Filter Set Topology
open scoped ENNReal

/-- If the exponential deficit integral at tilt two agrees locally with a
linear drift minus an exponent, its derivative is the tilted first moment. -/

theorem Kyprianou.Ch08.StageB.tilted_deficit_derivative_first_moment_at_two (ν : Measure ℝ) (d m : ℝ) (ψ : ℝ → ℝ)
    (hd : HasDerivAt ψ m 2)
    (hBase : IntegrableOn (fun z : ℝ => 1 - Real.exp (2 * z)) (Iio 0) ν)
    (hBound : IntegrableOn (fun z : ℝ => (-z) * Real.exp z) (Iio 0) ν)
    (hRep : ∀ a : ℝ, 1 < a → d * a - ψ a = ∫ z in Iio (0 : ℝ), (1 - Real.exp (a * z)) ∂ν) :
    (∫⁻ z in Iio (0 : ℝ), ENNReal.ofReal (Real.exp (2 * z)) * ENNReal.ofReal (-z) ∂ν) =
      ENNReal.ofReal (d - m) := by sorry
