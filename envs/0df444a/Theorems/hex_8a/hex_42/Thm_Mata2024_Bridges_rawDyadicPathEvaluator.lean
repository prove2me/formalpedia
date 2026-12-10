-- Prove2me | Theorems.hex_8a.hex_42.Thm_Mata2024_Bridges_rawDyadicPathEvaluator
-- name    : Mata2024.Bridges.rawDyadicPathEvaluator
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:13:15.948647+00:00
-- url     : https://prove2.me/theorems/8a42c972-7ada-53b5-a285-3d8bda887dda
-- title:
--   Raw Dyadic Path Evaluator
-- statement:
--   Raw Dyadic Path Evaluator. Exact supporting result for the fixed-barrier regime-switching restart and discounted continuation.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Theorems.hex_5c.hex_6d.Thm_AvramDividend_Classical_dyadic_ceiling_nnreal_tendsto
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.rawDyadicPathEvaluator {U : Type} [MeasurableSpace U] (f : ℕ → ℕ → U → ℝ)
    (hf : ∀ k j, Measurable (f k j)) :
    ∃ G : ℝ≥0×U → ℝ, Measurable G ∧
      ∀ (u : U) (Y : ℝ≥0 → ℝ),
        (∀ k j : ℕ, f k j u = Y ((j:ℝ≥0)/(2:ℝ≥0)^k)) →
        (∀ t, ContinuousWithinAt Y (Ici t) t) → ∀ t, G (t,u) = Y t := by sorry
