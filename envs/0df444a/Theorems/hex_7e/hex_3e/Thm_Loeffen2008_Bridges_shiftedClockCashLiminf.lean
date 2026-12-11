-- Prove2me | Theorems.hex_7e.hex_3e.Thm_Loeffen2008_Bridges_shiftedClockCashLiminf
-- name    : Loeffen2008.Bridges.shiftedClockCashLiminf
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T23:56:52.567344+00:00
-- url     : https://prove2.me/theorems/7e3eb338-c650-5f23-862f-53fcb12de1aa
-- title:
--   Delayed bounded-horizon cash Fatou bound
-- statement:
--   Shrinking positive delays in the strict pre-ruin cash window recover the undelayed payoff by Fatou, including a separate nonnegative cash term.
-- source:
--   Loeffen (2008), Lemma 4; https://arxiv.org/abs/0811.1862

import Mathlib
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Classical Topology
set_option autoImplicit false

theorem Loeffen2008.Bridges.shiftedClockCashLiminf (μ : Measure ℝ) (W : ℝ → ℝ≥0∞) (hW : Continuous W)
    (K : ℝ → ℝ≥0∞) (hK : Measurable K) (α : ℝ≥0∞) (hα : α ≠ ⊤)
    (T : ℝ) (τ : ℝ≥0∞) (h : ℕ → ℝ) (h₀ : Tendsto h atTop (𝓝 0)) :
    let E := fun a : ℝ => {s : ℝ | 0 < s ∧ s ≤ T ∧ ENNReal.ofReal (s+a) < τ}
    (∫⁻ s, K s ∂μ) + α*(∫⁻ s in E 0, W s ∂μ) ≤
      liminf (fun n => (∫⁻ s, K s ∂μ) + α*(∫⁻ s in E (h n), W (s+h n) ∂μ)) atTop := by sorry
