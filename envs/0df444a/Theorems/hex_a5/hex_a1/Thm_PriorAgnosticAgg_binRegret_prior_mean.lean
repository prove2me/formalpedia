-- Prove2me | Theorems.hex_a5.hex_a1.Thm_PriorAgnosticAgg_binRegret_prior_mean
-- name    : PriorAgnosticAgg.binRegret_prior_mean
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T10:03:20.9902+00:00
-- url     : https://prove2.me/theorems/a5a10bf1-1d40-550a-bef9-a842d33cfd78
-- title:
--   Always outputting the prior mean has worst-case regret exactly $1/4$ (Table 6)
-- statement:
--   Consider the trivial aggregator that ignores the reports and always outputs the prior mean $\mu=(1-\lambda)\theta_1+\lambda\theta_2$.
--
--   1. For every state space $0\le\theta_1\le\theta_2\le1$, every prior $\lambda\in[0,1]$ and all binary-signal probabilities $u_i,v_i\in[0,1]$, its regret on the conditionally independent binary-signal structure satisfies
--   $$L(\mu\mid\Theta,\pi)\le\tfrac14 .$$
--   2. The bound is attained: for $\Theta=\{0,1\}$, $\lambda=\tfrac12$ and two fully informed experts, $L=\tfrac14$.
--
--   Hence the worst-case regret of this baseline over binary conditionally independent structures is exactly $0.25$, the value listed in Table 6 for the known-marginal setting.
--
--   The regret of this aggregator is the variance of the omniscient forecast $\mathbb E[\theta\mid s_1,s_2]$. That variance is at most $(\theta_2-\mu)(\mu-\theta_1)\le\tfrac14(\theta_2-\theta_1)^2\le\tfrac14$.
-- source:
--   arXiv:2604.24517v2, Section 5.1 and Table 6, p. 23 (baseline 'Always Output Prior Mean', worst-case regret 0.2500)

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret

namespace PriorAgnosticAgg
theorem binRegret_prior_mean :
    (∀ θ₁ θ₂ lam u₁ v₁ u₂ v₂ : ℝ, 0 ≤ θ₁ → θ₁ ≤ θ₂ → θ₂ ≤ 1 → lam ∈ Set.Icc (0:ℝ) 1 →
      u₁ ∈ Set.Icc (0:ℝ) 1 → v₁ ∈ Set.Icc (0:ℝ) 1 → u₂ ∈ Set.Icc (0:ℝ) 1 → v₂ ∈ Set.Icc (0:ℝ) 1 →
      binRegret (fun _ _ => (1 - lam) * θ₁ + lam * θ₂) θ₁ θ₂ lam u₁ v₁ u₂ v₂ ≤ 1 / 4) ∧
    binRegret (fun _ _ => (1 - 1/2) * 0 + 1/2 * 1) 0 1 (1/2) 0 1 0 1 = 1 / 4 := by sorry
end PriorAgnosticAgg
