-- Prove2me | Theorems.hex_6e.hex_02.Thm_Kyprianou_Ch07_killedJointLaplaceExponentDiscountBoundsV1
-- name    : Kyprianou.Ch07.killedJointLaplaceExponentDiscountBoundsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T12:43:05.435522+00:00
-- url     : https://prove2.me/theorems/6e0284a5-de5a-5893-8353-523a6b7737e3
-- title:
--   Time-discount bounds for a killed joint Laplace exponent
-- statement:
--   If the joint, height-only and time-only killed Laplace transforms of nonnegative time and height coordinates have respective exponents b, a and c, then a ≤ b ≤ a+c. Independence of the coordinates is unnecessary.

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic
open MeasureTheory Filter Set
open scoped Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch07.killedJointLaplaceExponentDiscountBoundsV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S H : ℝ → Ω → ℝ) (alive : ℝ → Set Ω)
    (a b c : ℝ)
    (hNonneg : ∀ r : ℝ, 0 < r → ∀ᵐ w ∂P, 0 ≤ S r w ∧ 0 ≤ H r w)
    (hMeas : ∀ r : ℝ, 0 < r → MeasurableSet (alive r) ∧
      AEMeasurable (S r) P ∧ AEMeasurable (H r) P)
    (hA : ∀ r : ℝ, 0 < r →
      (∫ w, if w ∈ alive r then Real.exp (-H r w) else 0 ∂P) = Real.exp (-r*a))
    (hB : ∀ r : ℝ, 0 < r →
      (∫ w, if w ∈ alive r then Real.exp (-S r w-H r w) else 0 ∂P) = Real.exp (-r*b))
    (hC : ∀ r : ℝ, 0 < r →
      (∫ w, if w ∈ alive r then Real.exp (-S r w) else 0 ∂P) = Real.exp (-r*c)) :
    a ≤ b ∧ b ≤ a+c := by sorry
