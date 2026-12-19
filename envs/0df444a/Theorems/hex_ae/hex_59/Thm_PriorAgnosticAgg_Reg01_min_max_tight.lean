-- Prove2me | Theorems.hex_ae.hex_59.Thm_PriorAgnosticAgg_Reg01_min_max_tight
-- name    : PriorAgnosticAgg.Reg01_min_max_tight
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T09:36:21.918323+00:00
-- url     : https://prove2.me/theorems/ae59e2c2-df6f-5a5b-873b-1a4606efc6db
-- title:
--   $\min,\max$, states $\{0,1\}$: $0.30097\le\mathrm{Reg}\le0.301$
-- statement:
--   **Minimum and maximum with known states $\{0,1\}$.** Fix the state space to $\Theta=\{0,1\}$ and allow arbitrary (possibly correlated) information structures. Let $\mathrm{Reg}_{\{0,1\}}(f)$ be the worst-case regret over this class; its minimax value is $\tfrac14$ (Corollary 4.2, whose hard instance uses $\Theta=\{0,1\}$). Then
--   $$0.30097\le\mathrm{Reg}_{\{0,1\}}(\min)\le0.301,\qquad 0.30097\le\mathrm{Reg}_{\{0,1\}}(\max)\le0.301 .$$
--
--   So fixing the states to $\{0,1\}$ does not reduce the worst case of the order-statistic aggregators: the extremal parity structures already have states in $\{0,1\}$.
--
--   **Formalization Note.** $\mathrm{Reg}_{\{0,1\}}$ is `Reg f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1)`.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 18-19): general information structures, minimax 1/4, lower bound with Theta = {0,1}

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem Reg01_min_max_tight :
    (((30097 / 100000 : ℝ) : EReal) ≤ Reg.{u} (fun x₁ x₂ => min x₁ x₂) (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) ∧
      Reg.{u} (fun x₁ x₂ => min x₁ x₂) (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) ≤ ((301 / 1000 : ℝ) : EReal)) ∧
    (((30097 / 100000 : ℝ) : EReal) ≤ Reg.{u} (fun x₁ x₂ => max x₁ x₂) (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) ∧
      Reg.{u} (fun x₁ x₂ => max x₁ x₂) (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) ≤ ((301 / 1000 : ℝ) : EReal)) := by sorry
end PriorAgnosticAgg
