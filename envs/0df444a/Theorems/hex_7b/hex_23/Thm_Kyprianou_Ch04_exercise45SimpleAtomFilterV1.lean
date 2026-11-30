-- Prove2me | Theorems.hex_7b.hex_23.Thm_Kyprianou_Ch04_exercise45SimpleAtomFilterV1
-- name    : Kyprianou.Ch04.exercise45SimpleAtomFilterV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T11:31:03.133526+00:00
-- url     : https://prove2.me/theorems/7b233c50-be6a-4ffe-84c0-e8000eaf9463
-- title:
--   Zero-one atomic masses yield a finite unit-atom representation
-- statement:
--   Zero-one atomic masses yield a finite unit-atom representation
-- source:
--   Kyprianou Exercise 4.5

import Mathlib
open MeasureTheory Filter Set
open scoped ENNReal Classical
set_option autoImplicit false

/-- A finite atomic representation with zero-one masses has a unit-atom representation. -/
theorem Kyprianou.Ch04.exercise45SimpleAtomFilterV1 (μ : Measure (ℝ × ℝ)) (S : Finset (ℝ × ℝ))
    (hS : μ = ∑ p ∈ S, μ {p} • Measure.dirac p)
    (hUnit : ∀ p : ℝ × ℝ, μ {p} = 0 ∨ μ {p} = 1) :
    ∃ F : Finset (ℝ × ℝ),
      (∀ p, p ∈ F ↔ μ {p} = 1) ∧
      μ = ∑ p ∈ F, Measure.dirac p := by
  sorry
