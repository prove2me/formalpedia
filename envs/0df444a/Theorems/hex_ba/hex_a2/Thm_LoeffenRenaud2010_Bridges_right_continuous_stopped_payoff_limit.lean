-- Prove2me | Theorems.hex_ba.hex_a2.Thm_LoeffenRenaud2010_Bridges_right_continuous_stopped_payoff_limit
-- name    : LoeffenRenaud2010.Bridges.right_continuous_stopped_payoff_limit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T10:30:17.53948+00:00
-- url     : https://prove2.me/theorems/baa273c8-3515-5ba4-91c3-fdd8fb7bf440
-- title:
--   Uniform reserve approximation and a decreasing ruin clock give terminal payoff convergence
-- statement:
--   Treat infinite ruin separately; at finite ruin apply right continuity and uniform reserve approximation.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Tactic.Linarith

open Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.right_continuous_stopped_payoff_limit (T : ℕ → ℝ≥0∞) (T₀ : ℝ≥0∞)
    (hT : Tendsto T atTop (𝓝 T₀)) (hge : ∀ n : ℕ, T₀ ≤ T n)
    (U : ℕ → ℝ≥0 → ℝ) (U₀ : ℝ≥0 → ℝ)
    (b : ℕ → ℝ) (hb : Tendsto b atTop (𝓝 0))
    (hU : ∀ n t, ‖U n t - U₀ t‖ ≤ b n)
    (hR : ContinuousWithinAt U₀ (Ici T₀.toNNReal) T₀.toNNReal)
    (q S K : ℝ) :
    Tendsto (fun n => if T n = ⊤ then 0 else
        Real.exp (-q*(T n).toReal)*(S+K*U n (T n).toNNReal))
      atTop (𝓝 (if T₀ = ⊤ then 0 else
        Real.exp (-q*T₀.toReal)*(S+K*U₀ T₀.toNNReal))) := by
  sorry
