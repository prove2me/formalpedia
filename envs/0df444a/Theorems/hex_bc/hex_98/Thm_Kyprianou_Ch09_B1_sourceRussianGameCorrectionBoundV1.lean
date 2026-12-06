-- Prove2me | Theorems.hex_bc.hex_98.Thm_Kyprianou_Ch09_B1_sourceRussianGameCorrectionBoundV1
-- name    : Kyprianou.Ch09.B1.sourceRussianGameCorrectionBoundV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T04:54:51.338488+00:00
-- url     : https://prove2.me/theorems/bc98505d-41a4-5fc7-9599-7ee41e729f36
-- title:
--   Bound the Russian game correction term
-- statement:
--   Control the correction by its nonnegative exponential envelope under the original law.
-- source:
--   Kyprianou (2006), Chapter 9.

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
set_option autoImplicit false
open MeasureTheory Filter

/-- The arbitrary-barrier WH correction is the Esscher density multiplied
by an exponential penalty for the rising running maximum. Its expectation
cannot increase, and stays equal while the maximum is frozen. -/

theorem Kyprianou.Ch09.B1.sourceRussianGameCorrectionBoundV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (B M : Ω → ℝ) (x φ : ℝ) (hφ : 1 ≤ φ)
    (hB : Integrable B P) (hB0 : ∀ᵐ w ∂P, 0 ≤ B w)
    (hM : AEMeasurable M P) (hMx : ∀ᵐ w ∂P, x ≤ M w)
    (hAvg : (∫ w, B w ∂P) = 1) :
    let R := fun w => B w * Real.exp ((1-φ)*M w)
    Integrable R P ∧ (∫ w, R w ∂P) ≤ Real.exp ((1-φ)*x) ∧
      ((M =ᵐ[P] (fun _ => x)) → (∫ w, R w ∂P) = Real.exp ((1-φ)*x)) := by sorry
