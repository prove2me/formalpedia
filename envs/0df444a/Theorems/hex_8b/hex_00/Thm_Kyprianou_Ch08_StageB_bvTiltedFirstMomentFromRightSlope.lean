-- Prove2me | Theorems.hex_8b.hex_00.Thm_Kyprianou_Ch08_StageB_bvTiltedFirstMomentFromRightSlope
-- name    : Kyprianou.Ch08.StageB.bvTiltedFirstMomentFromRightSlope
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:36:57.375596+00:00
-- url     : https://prove2.me/theorems/8b00f725-8cb9-530d-82ab-aac59abc470f
-- title:
--   Tilted first negative jump moment equals physical drift minus right slope
-- statement:
--   For the bounded-variation exponent written as physical drift minus actual jump deficit, every finite right slope at a nonnegative tilt gives the exact tilted negative first moment. The drift minus that slope is nonnegative.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Filter Set MeasureTheory
open scoped ENNReal Topology
set_option autoImplicit false

/-- A finite right slope of a bounded-variation Laplace exponent
    identifies the exact tilted negative first moment, also at tilt zero. -/

theorem Kyprianou.Ch08.StageB.bvTiltedFirstMomentFromRightSlope (ν : Measure ℝ) (ψ : ℝ → ℝ) (d c s : ℝ) (hc : 0 ≤ c)
    (hG : ∀ b : ℝ, 0 ≤ b →
      IntegrableOn (fun z : ℝ => 1-Real.exp (b*z)) (Iio 0) ν ∧
        ψ b = d*b - ∫ z in Iio (0 : ℝ), 1-Real.exp (b*z) ∂ν)
    (hS : Tendsto (fun h : ℝ => (ψ (c+h)-ψ c)/h) (𝓝[>] 0) (𝓝 s)) :
    0 ≤ d-s ∧
    (∫⁻ z in Iio (0 : ℝ), ENNReal.ofReal (Real.exp (c*z)) * ENNReal.ofReal (-z) ∂ν) =
      ENNReal.ofReal (d-s) := by sorry
