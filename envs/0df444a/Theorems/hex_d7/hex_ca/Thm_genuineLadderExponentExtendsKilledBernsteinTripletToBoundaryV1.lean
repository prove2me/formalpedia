-- Prove2me | Theorems.hex_d7.hex_ca.Thm_genuineLadderExponentExtendsKilledBernsteinTripletToBoundaryV1
-- name    : genuineLadderExponentExtendsKilledBernsteinTripletToBoundaryV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T18:24:03.78955+00:00
-- url     : https://prove2.me/theorems/d7ca7032-5611-58a9-9704-3aeda4fd67dc
-- title:
--   Killed Bernstein representation on the closed right half-plane
-- statement:
--   An analytic ladder exponent with killed Bernstein representation on positive real arguments has the same representation on the imaginary boundary.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.6(i).

import Theorems.hex_26.hex_a7.Thm_Kyprianou_Ch06_closedRightHalfPlaneIdentity
import Theorems.hex_3e.hex_34.Thm_Kyprianou_Ch02_subordinatorExponentComplexLaplaceAnalyticV1
import Theorems.hex_00.hex_a4.Thm_complexExponentialSemigroupParameterUniqueV1
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic
open Set MeasureTheory
open scoped NNReal
set_option autoImplicit false

theorem genuineLadderExponentExtendsKilledBernsteinTripletToBoundaryV1
    (κ : ℂ → ℂ) (η d : ℝ) (ν : Measure ℝ) (hd : 0 ≤ d)
    (hν : Integrable (fun x : ℝ => min (1:ℝ) |x|) (ν.restrict (Ioi 0)))
    (hκ : DiffContOnCl ℂ κ {z : ℂ | 0 < z.re})
    (hr : ∀ q : ℝ, 0 < q → κ (q:ℂ) = (η:ℂ) +
      ((d:ℂ)*(q:ℂ) + ∫ x in Ioi (0:ℝ), (1-Complex.exp (-(q:ℂ)*(x:ℂ))) ∂ν)) :
    ∀ z : ℂ, 0 ≤ z.re → κ z = (η:ℂ) +
      ((d:ℂ)*z + ∫ x in Ioi (0:ℝ), (1-Complex.exp (-z*(x:ℂ))) ∂ν) := by sorry
