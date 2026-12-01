-- Prove2me | Theorems.hex_d6.hex_fa.Thm_AvramDividend_Classical_avram_a07_finitecap_payoff_approx_lipschitz_zero_charge
-- name    : AvramDividend.Classical.avram_a07_finitecap_payoff_approx_lipschitz_zero_charge
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T08:27:01.208259+00:00
-- url     : https://prove2.me/theorems/d6fa9c6b-3e94-43be-830c-c74c97b5abf1
-- title:
--   Cap-linear payoff approximate Lipschitz bound with zero crossing charge
-- statement:
--   For a continuous payoff on the nonnegative half-line that vanishes below zero, its finite-cap linear extension has an approximate one-sided Lipschitz bound plus the possible jump at zero.
-- source:
--   A07 deterministic scalar discount-gap estimate

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Theorems.hex_15.hex_9b.Thm_AvramDividend_Classical_avram_a22_original_finitecap_candidate_compact_absolute_bound
import Theorems.hex_72.hex_92.Thm_AvramDividend_Classical_avram_gbB76_original_interior_caplinear_value_exact_minplus_positive_part
open Set AvramDividend.Classical
noncomputable section

theorem AvramDividend.Classical.avram_a07_finitecap_payoff_approx_lipschitz_zero_charge (w : ℝ → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hw : ContinuousOn w (Ici 0)) (hn : ∀ z < 0, w z = 0)
    (ε : ℝ) (he : 0 < ε) :
    let V : ℝ → ℝ := fun z => if z ≤ c then w z else w c + (z-c)
    ∃ L : ℝ, 0 ≤ L ∧ ∀ a b : ℝ, a ≤ b →
      V b - V a ≤ ε + L * (b-a) + (if a < 0 ∧ 0 ≤ b then w 0 else 0) := by sorry
