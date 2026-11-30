-- Prove2me | Theorems.hex_b7.hex_71.Thm_Kyprianou_Ch04_exercise45MarkedWindowFilterGraphV1
-- name    : Kyprianou.Ch04.exercise45MarkedWindowFilterGraphV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T11:38:46.445071+00:00
-- url     : https://prove2.me/theorems/b771efaf-4b77-47df-977b-6a025faf7a0e
-- title:
--   Restrict a fine source atom window to an arbitrary separated mark set
-- statement:
--   Restrict a fine source atom window to an arbitrary separated mark set
-- source:
--   Kyprianou Exercise 4.5

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal Classical
set_option autoImplicit false

/-- Restrict a sufficiently fine source window to an arbitrary separated mark set. -/
theorem Kyprianou.Ch04.exercise45MarkedWindowFilterGraphV1 (μ : Measure (ℝ × ℝ)) (H T : NNReal) (hTH : T ≤ H)
    (a c : ℝ) (hc : c < a) (ha : 0 < a)
    (A : Set (ℝ × ℝ)) (F : Finset (ℝ × ℝ))
    (hF : μ.restrict (Ioc (0:ℝ) (H:ℝ) ×ˢ {x : ℝ | c ≤ |x|}) =
      ∑ p ∈ F, Measure.dirac p)
    (hmem : ∀ p, p ∈ F ↔ p ∈ A ∧ c ≤ |p.2|)
    (f l : NNReal → ℝ)
    (hgraph : ∀ t : NNReal, 0 < t → t ≤ T → ∀ x : ℝ,
      ((t:ℝ),x) ∈ A ↔ f t - l t = x ∧ x ≠ 0)
    (B : Set ℝ) (hB : MeasurableSet B) (hsep : B ⊆ {x : ℝ | a < |x|}) :
    ∃ G : Finset (ℝ × ℝ),
      μ.restrict (Ioc (0:ℝ) (T:ℝ) ×ˢ B) = ∑ p ∈ G, Measure.dirac p ∧
      ∀ p, p ∈ G ↔ ∃ t : NNReal, 0 < t ∧ f t ≠ l t ∧
        ((t:ℝ),f t-l t) ∈ Icc (0:ℝ) (T:ℝ) ×ˢ B ∧
        p = ((t:ℝ),f t-l t) := by
  sorry
