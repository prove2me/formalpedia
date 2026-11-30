-- Prove2me | Theorems.hex_d8.hex_ef.Thm_Kyprianou_Ch04_exercise45FiniteAtomicClockJumpV1
-- name    : Kyprianou.Ch04.exercise45FiniteAtomicClockJumpV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T08:26:14.929232+00:00
-- url     : https://prove2.me/theorems/d8ef26e0-425f-42e8-9a6f-d0f54a86c9af
-- title:
--   Exact time-fibre jump of a finite atomic cumulative mark integral
-- statement:
--   For a finite atomic measure on time-mark space, the cumulative marked integral plus a linear drift has a left limit and its jump is the integral over the time fibre.
-- source:
--   Kyprianou Exercise 4.5

import Mathlib
open MeasureTheory Filter Set
open scoped NNReal ENNReal Classical Topology
set_option autoImplicit false

/-- Exact jump of a finite atomic cumulative mark integral. -/
theorem Kyprianou.Ch04.exercise45FiniteAtomicClockJumpV1 (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ]
    (S : Finset (ℝ × ℝ))
    (hS : μ = ∑ p ∈ S, μ {p} • Measure.dirac p)
    (b : ℝ) (t : NNReal) (ht : 0 < t) :
    let f : NNReal → ℝ := fun s => b * (s : ℝ) +
      ∫ p in {p : ℝ × ℝ | p.1 ≤ (s : ℝ)}, p.2 ∂μ
    ∃ l : ℝ, Tendsto f (nhdsWithin t (Iio t)) (nhds l) ∧
      f t - l = ∫ p in {(t : ℝ)} ×ˢ (univ : Set ℝ), p.2 ∂μ := by
  sorry
