-- Prove2me | Theorems.hex_58.hex_a1.Thm_Kyprianou_Ch08_StageB_strict_ruin_upper_lag_payoff_dominated
-- name    : Kyprianou.Ch08.StageB.strict_ruin_upper_lag_payoff_dominated
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:53:50.381051+00:00
-- url     : https://prove2.me/theorems/58a19f3f-bf43-5f14-9249-eb53c9aa6237
-- title:
--   One integrable coarse reward dominates fine-grid joint ruin payoffs
-- statement:
--   For nested upper approximations of a common right-continuous initially nonnegative reserve, with at most unit lag, each nonnegatively discounted exponential ruin payoff is bounded by a constant plus a fixed multiple of the undiscounted coarse payoff.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open Set Filter Topology Kyprianou.Ch08
open scoped NNReal ENNReal Topology

theorem Kyprianou.Ch08.StageB.strict_ruin_upper_lag_payoff_dominated (U : ℝ≥0 → ℝ) (V : ℕ → ℝ≥0 → ℝ)
    (q θ a : ℝ) (hq : 0 ≤ q) (ha : 0 ≤ a) (hU0 : 0 ≤ U 0)
    (hL : ∀ n t, U t ≤ V n t) (hU : ∀ n t, V n t ≤ U t + 1)
    (hNest : ∀ n t, V n t ≤ V 0 t)
    (hrc : ∀ t, ContinuousWithinAt U (Ici t) t) :
    let σ : ℕ → ℝ≥0∞ := fun n => tauMinus (fun t (_ : Unit) => V n t) 0 ()
    let payoff := fun (d : ℝ) (n : ℕ) => if σ n = ⊤ then 0 else
      Real.exp (-d * ((σ n).toNNReal : ℝ) - θ * (a - V n (σ n).toNNReal))
    ∀ n, |payoff q n| ≤ Real.exp (|θ| * (a + 1)) + Real.exp |θ| * payoff 0 0 := by sorry
