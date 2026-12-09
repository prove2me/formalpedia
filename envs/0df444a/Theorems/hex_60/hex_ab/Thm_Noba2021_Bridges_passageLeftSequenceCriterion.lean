-- Prove2me | Theorems.hex_60.hex_ab.Thm_Noba2021_Bridges_passageLeftSequenceCriterion
-- name    : Noba2021.Bridges.passageLeftSequenceCriterion
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:03:08.12825+00:00
-- url     : https://prove2.me/theorems/60ab4823-0e36-5932-b517-88351a1b16b6
-- title:
--   Monotone left-sequence criterion for extended passage
-- statement:
--   A cofinal sequence and its supremum determine the left limit.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Mathlib
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.passageLeftSequenceCriterion (T : ℝ → ℝ≥0∞) (hT : Monotone T) (a : ℝ) (b : ℕ → ℝ)
    (hb : ∀ n, b n < a) (hc : Tendsto b atTop (𝓝 a))
    (h : (⨆ n, T (b n)) = T a) : Tendsto T (𝓝[<]a) (𝓝 (T a)) := by sorry
