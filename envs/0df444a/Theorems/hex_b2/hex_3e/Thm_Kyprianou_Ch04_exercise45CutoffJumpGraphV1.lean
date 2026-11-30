-- Prove2me | Theorems.hex_b2.hex_3e.Thm_Kyprianou_Ch04_exercise45CutoffJumpGraphV1
-- name    : Kyprianou.Ch04.exercise45CutoffJumpGraphV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T11:38:43.395795+00:00
-- url     : https://prove2.me/theorems/b23e48dd-9e66-4bfc-a76e-83803aa6a48e
-- title:
--   Uniform limits of finite marked step paths have exact source atom graphs
-- statement:
--   Uniform limits of finite marked step paths have exact source atom graphs
-- source:
--   Kyprianou Exercise 4.5

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal Classical Topology
set_option autoImplicit false

/-- The uniform limit of simple finite marked steps has exactly the retained atom graph. -/
theorem Kyprianou.Ch04.exercise45CutoffJumpGraphV1 (A : Set (ℝ × ℝ)) (F : ℕ → Finset (ℝ × ℝ))
    (e d : ℕ → ℝ) (he : Tendsto e atTop (nhds 0))
    (hmark : ∀ p ∈ A, p.2 ≠ 0)
    (hmem : ∀ n p, p ∈ F n ↔ p ∈ A ∧ e n ≤ |p.2|)
    (hinj : ∀ n p, p ∈ F n → ∀ q ∈ F n, p.1 = q.1 → p = q)
    (f : NNReal → ℝ) (T t : NNReal) (ht : 0 < t) (htT : t ≤ T) (l : ℝ)
    (hl : Tendsto f (nhdsWithin t (Iio t)) (nhds l))
    (hu : ∀ δ : ℝ, 0 < δ → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ s ≤ T,
      |d n * (s:ℝ) + (∑ p ∈ F n, if p.1 ≤ (s:ℝ) then p.2 else 0) - f s| < δ) :
    ∀ x : ℝ, ((t:ℝ),x) ∈ A ↔ f t - l = x ∧ x ≠ 0 := by
  sorry
