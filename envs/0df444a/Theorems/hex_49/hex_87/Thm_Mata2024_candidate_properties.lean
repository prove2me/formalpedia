-- Prove2me | Theorems.hex_49.hex_87.Thm_Mata2024_candidate_properties
-- name    : Mata2024.candidate_properties
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T13:17:24.922474+00:00
-- url     : https://prove2.me/theorems/4987bc1f-5f53-5c93-9b6b-fd35a9ac8be1
-- title:
--   Remark 2.4: finite eligible candidate
-- statement:
--   The candidate is a finite nonnegative eligible barrier. Below it the criterion is at least one; at and above it the criterion is at most one. With downward regularity the candidate is positive and the criterion equals one. A zero candidate requires bounded variation, nonnegative adjusted drift and finite negative jump activity.
-- source:
--   Mata López et al. (2024), arXiv:2306.12374v2, Remark 2.4.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace Mata2024

theorem candidate_properties {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q r β : ℝ) (hq : 0 < q) (hr : 0 < r) (hβ : 1 < β) (w : ℝ → ℝ) (hw : Payoff w (q+r) r β) :
  let b := candidate M (q+r) r β w;
    ({a : ℝ | 0 ≤ a ∧ g M (q+r) r β w a < 1}).Nonempty ∧
    0 ≤ b ∧ Eligible M b ∧
    (∀ a ≥ 0, a < b → 1 ≤ g M (q+r) r β w a) ∧
    (∀ a ≥ b, g M (q+r) r β w a ≤ 1) ∧
    (downRegular M → 0 < b ∧ g M (q+r) r β w b = 1) ∧
    (b = 0 → BV M ∧ 0 ≤ adjustedDrift M ∧ M.ν (Iio 0) < ⊤) := by
  sorry

end Mata2024
