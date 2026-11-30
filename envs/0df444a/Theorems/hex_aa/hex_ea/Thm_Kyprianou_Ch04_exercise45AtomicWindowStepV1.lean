-- Prove2me | Theorems.hex_aa.hex_ea.Thm_Kyprianou_Ch04_exercise45AtomicWindowStepV1
-- name    : Kyprianou.Ch04.exercise45AtomicWindowStepV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T11:23:07.009803+00:00
-- url     : https://prove2.me/theorems/aaea2659-62d8-4a66-b398-b535d09e4384
-- title:
--   Finite unit-atom windows yield exact cumulative marked sums
-- statement:
--   Finite unit-atom windows yield exact cumulative marked sums
-- source:
--   Kyprianou Exercise 4.5

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal Classical
set_option autoImplicit false

/-- A finite unit-atom window gives the cumulative marked sum at earlier times. -/
theorem Kyprianou.Ch04.exercise45AtomicWindowStepV1 (μ : Measure (ℝ × ℝ)) (F : Finset (ℝ × ℝ))
    (B : Set ℝ) (H : NNReal)
    (hF : μ.restrict (Ioc (0 : ℝ) (H : ℝ) ×ˢ B) =
      ∑ p ∈ F, Measure.dirac p) (s : NNReal) (hs : s ≤ H) :
    (∫ p in Ioc (0 : ℝ) (s : ℝ) ×ˢ B, p.2 ∂μ) =
      ∑ p ∈ F, if p.1 ≤ (s : ℝ) then p.2 else 0 := by
  sorry
