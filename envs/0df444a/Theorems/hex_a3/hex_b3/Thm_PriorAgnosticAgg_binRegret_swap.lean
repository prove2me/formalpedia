-- Prove2me | Theorems.hex_a3.hex_b3.Thm_PriorAgnosticAgg_binRegret_swap
-- name    : PriorAgnosticAgg.binRegret_swap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T15:45:09.883182+00:00
-- url     : https://prove2.me/theorems/a3b3a3c1-36e9-5f8f-8ef5-9109b57cf946
-- title:
--   Binary-signal regret is invariant under exchanging the experts
-- statement:
--   Let $L(f\mid\Theta,\pi)$ denote the regret of an aggregation function $f$ on the conditionally independent binary-signal structure of the proof of Theorem 3.2. That structure has state space $\{\theta_1,\theta_2\}$, prior $\Pr[\theta=\theta_2]=\lambda$, and signal probabilities $u_i=\Pr[s_i=\mathrm H\mid\theta_1]$ and $v_i=\Pr[s_i=\mathrm H\mid\theta_2]$ for expert $i$.
--
--   Exchanging the roles of the two experts does not change the regret, provided the aggregator's arguments are exchanged as well. For every $f$ and all parameters,
--   $$L\big((x_1,x_2)\mapsto f(x_2,x_1)\;\big|\;\theta_1,\theta_2,\lambda;(u_2,v_2),(u_1,v_1)\big)=L\big(f\;\big|\;\theta_1,\theta_2,\lambda;(u_1,v_1),(u_2,v_2)\big).$$
--   This is the binary-signal form of the expert-relabelling symmetry. For a symmetric aggregator such as $f_\alpha$, it shows that the seven-parameter worst-case programs behind Theorem 3.2 and Propositions 3.5 and 5.3 may assume an ordering of the two experts.
--
--   **Formalization Note** $L(f\mid\Theta,\pi)$ for binary-signal structures is the mission's definition `binRegret f θ₁ θ₂ λ u₁ v₁ u₂ v₂`, with $u_i=\Pr[s_i=\mathrm H\mid\theta_1]$ and $v_i=\Pr[s_i=\mathrm H\mid\theta_2]$.
-- source:
--   arXiv:2604.24517v2, proof of Theorem 3.2 (seven-variable program for L(f|Θ,π) on binary-signal CI structures), pp. 11-12

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret

namespace PriorAgnosticAgg
theorem binRegret_swap (f : ℝ → ℝ → ℝ) (θ₁ θ₂ lam u₁ v₁ u₂ v₂ : ℝ) :
    binRegret (fun x₁ x₂ => f x₂ x₁) θ₁ θ₂ lam u₂ v₂ u₁ v₁ = binRegret f θ₁ θ₂ lam u₁ v₁ u₂ v₂ := by sorry
end PriorAgnosticAgg
