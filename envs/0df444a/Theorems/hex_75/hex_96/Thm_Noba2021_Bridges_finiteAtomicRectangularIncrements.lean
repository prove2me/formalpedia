-- Prove2me | Theorems.hex_75.hex_96.Thm_Noba2021_Bridges_finiteAtomicRectangularIncrements
-- name    : Noba2021.Bridges.finiteAtomicRectangularIncrements
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:21:38.342127+00:00
-- url     : https://prove2.me/theorems/75966a3f-2ea4-5026-96c9-0af3054dceb0
-- title:
--   Additive natural increments in a locally finite atomic measure
-- statement:
--   Recover cumulative additivity, monotonicity and the exact rectangular increments from locally finite natural counts.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.finiteAtomicRectangularIncrements (M : Measure (ℝ≥0 × ℝ))
    (hN : ∀ S : Set (ℝ≥0 × ℝ), NullMeasurableSet S M)
    (hFin : ∀ (t : ℝ≥0) (S : Set (ℝ≥0 × ℝ)), (∀ a∈S, a.1≤t) → ∃ n : ℕ, M S=(n:ℝ≥0∞)) :
    let C (s t : ℝ≥0) (B : Set ℝ) := ⌊(M (Ioc s t ×ˢ B)).toReal⌋₊
    (∀ B : Set ℝ, C 0 0 B=0) ∧
    (∀ (t : ℝ≥0) (A B : Set ℝ), Disjoint A B → C 0 t (A∪B)=C 0 t A+C 0 t B) ∧
    (∀ B : Set ℝ, Monotone (fun t => C 0 t B)) ∧
    (∀ (s t : ℝ≥0) (B : Set ℝ), s≤t → C 0 t B-C 0 s B=C s t B) := by sorry
