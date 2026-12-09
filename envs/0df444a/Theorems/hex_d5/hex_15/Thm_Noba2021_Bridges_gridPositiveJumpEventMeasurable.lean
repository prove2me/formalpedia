-- Prove2me | Theorems.hex_d5.hex_15.Thm_Noba2021_Bridges_gridPositiveJumpEventMeasurable
-- name    : Noba2021.Bridges.gridPositiveJumpEventMeasurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:35:56.047244+00:00
-- url     : https://prove2.me/theorems/d5159391-ec85-5db2-bf5e-d0b4669e9cc3
-- title:
--   Finite-grid test for a positive jump is measurable in the past filtration
-- statement:
--   All grid samples precede the prefix endpoint, and the large-increment recurrence event uses only countable unions and intersections.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.gridPositiveJumpEventMeasurable {Ω : Type} [mΩ : MeasurableSpace Ω] (F : Filtration ℝ≥0 mΩ)
    (X : ℝ≥0 → Ω → ℝ) (hX : Adapted F X) (T : ℝ≥0) :
    let δ (n : ℕ) := (T:ℝ)/((n:ℝ)+1)
    let e (n i : ℕ) := Real.toNNReal ((i:ℝ)*δ n)
    MeasurableSet[F T] {ω | ∃ m : ℕ, ∃ᶠ n : ℕ in atTop, ∃ i < n+1,
        1/((m:ℝ)+1)<X (e n (i+1)) ω-X (e n i) ω} := by sorry
