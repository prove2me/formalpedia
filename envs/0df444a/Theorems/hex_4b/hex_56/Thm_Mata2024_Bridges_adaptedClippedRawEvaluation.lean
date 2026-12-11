-- Prove2me | Theorems.hex_4b.hex_56.Thm_Mata2024_Bridges_adaptedClippedRawEvaluation
-- name    : Mata2024.Bridges.adaptedClippedRawEvaluation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:50:57.982181+00:00
-- url     : https://prove2.me/theorems/4b564b99-7941-5150-985f-5f32b492c2bc
-- title:
--   Adapted Clipped Raw Evaluation
-- statement:
--   Adapted Clipped Raw Evaluation. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.adaptedClippedRawEvaluation {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 mΩ) (Z : ℝ≥0→Ω→ℝ) (hZ : Adapted F Z)
    (hC : ∀ᵐ ω ∂P, ∀ t, ContinuousWithinAt (fun s => Z s ω) (Ici t) t)
    (u : ℝ≥0) :
    ∃ G : ℝ≥0×Ω→ℝ, Measurable[(inferInstance : MeasurableSpace ℝ≥0).prod (F u)] G ∧
      ∀ᵐ ω ∂P, ∀ t, G (t,ω) = Z (min u t) ω := by sorry
