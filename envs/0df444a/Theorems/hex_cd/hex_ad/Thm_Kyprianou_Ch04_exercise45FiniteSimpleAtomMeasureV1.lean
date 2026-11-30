-- Prove2me | Theorems.hex_cd.hex_ad.Thm_Kyprianou_Ch04_exercise45FiniteSimpleAtomMeasureV1
-- name    : Kyprianou.Ch04.exercise45FiniteSimpleAtomMeasureV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T11:21:05.344868+00:00
-- url     : https://prove2.me/theorems/cdada937-4206-5445-bb4d-d3f46189a2c6
-- title:
--   Integer-valued finite atomic measures with simple time fibres have unit atoms
-- statement:
--   Integer-valued finite atomic measures with simple time fibres have unit atoms
-- source:
--   Kyprianou Exercise 4.5

import Mathlib
open MeasureTheory Filter Set
open scoped ENNReal Classical
set_option autoImplicit false

/-- An integer-valued finite atomic measure with simple time fibres has unit atoms. -/
theorem Kyprianou.Ch04.exercise45FiniteSimpleAtomMeasureV1 (μ : Measure (ℝ × ℝ)) (S : Finset (ℝ × ℝ))
    (hS : μ = ∑ p ∈ S, μ {p} • Measure.dirac p)
    (hNat : ∀ p : ℝ × ℝ, ∃ n : ℕ, μ {p} = n)
    (hSimple : ∀ t : ℝ, μ ({t} ×ˢ (univ : Set ℝ)) ≤ 1) :
    ∃ F : Finset (ℝ × ℝ),
      (∀ p, p ∈ F ↔ μ {p} = 1) ∧
      μ = ∑ p ∈ F, Measure.dirac p ∧
      (∀ p ∈ F, ∀ q ∈ F, p.1 = q.1 → p = q) := by
  sorry
