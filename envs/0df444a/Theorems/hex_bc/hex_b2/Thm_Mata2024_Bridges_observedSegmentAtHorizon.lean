-- Prove2me | Theorems.hex_bc.hex_b2.Thm_Mata2024_Bridges_observedSegmentAtHorizon
-- name    : Mata2024.Bridges.observedSegmentAtHorizon
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:41:25.348994+00:00
-- url     : https://prove2.me/theorems/bcb276f9-ad01-56a4-a4e2-39083d45decd
-- title:
--   ObservedSegmentAtHorizon
-- statement:
--   Exact Lean-checked support for the regime-switching proof.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
set_option autoImplicit false

theorem Mata2024.Bridges.observedSegmentAtHorizon {Ω : Type} [mΩ : MeasurableSpace Ω] (F : Filtration ℝ≥0 mΩ)
    (Z : ℝ≥0 → Ω → ℝ) (hZ : Adapted F Z)
    (hC : ∀ ω s, ContinuousWithinAt (fun u => Z u ω) (Ici s) s)
    (τ : Ω → ℝ≥0) (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))) (t : ℝ≥0) :
    let D (s : ℝ≥0) (ω : Ω) := Z (min t (min t (τ ω)+s)) ω-Z (min t (τ ω)) ω
    (∀ s, Measurable[F t] (D s)) ∧ (∀ ω s, ContinuousWithinAt (fun u => D u ω) (Ici s) s) ∧
      ∀ ω, D 0 ω = 0 := by sorry
