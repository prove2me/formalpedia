-- Prove2me | Theorems.hex_a2.hex_07.Thm_PriorAgnosticAgg_binRegret_follow_le
-- name    : PriorAgnosticAgg.binRegret_follow_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:01:00.362686+00:00
-- url     : https://prove2.me/theorems/a2076831-877c-55df-af9b-4d323a381502
-- title:
--   Following one expert: $L\le\lambda(1-\lambda)(\theta_2-\theta_1)^2$
-- statement:
--   **Following one expert costs at most $\lambda(1-\lambda)(\theta_2-\theta_1)^2$.** Consider the binary-signal conditionally independent structures of the proof of Theorem 3.2. The state space is $\Theta=\{\theta_1,\theta_2\}$, the prior is $\Pr[\theta=\theta_2]=\lambda$, and expert $i$ sees the signal `true` with probability $u_i$ in state $\theta_1$ and $v_i$ in state $\theta_2$. Let $L(f)$ be the expected squared distance between $f(x_1,x_2)$ and the omniscient forecast $\mathbb E[\theta\mid s_1,s_2]$. The aggregator that simply reports expert 1's forecast, $f(x_1,x_2)=x_1$, satisfies
--   $$L(x_1)\ \le\ \lambda(1-\lambda)\,(\theta_2-\theta_1)^2\ \le\ \frac{(\theta_2-\theta_1)^2}4 .$$
--
--   The bound is attained when expert 1 is uninformed and expert 2 is perfectly informed. It is the second ingredient, next to the simple-averaging bound, of the exact worst-case regret of linear opinion pools.
-- source:
--   arXiv:2604.24517v2, Section 3.3 and Tables 2/4 (Simple Averaging baseline); proof of Theorem 3.2 (binary-signal regret L(f | Θ, π)); linear opinion pools (Section 1, 'linear pooling')

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret

namespace PriorAgnosticAgg
theorem binRegret_follow_le (θ₁ θ₂ lam u₁ v₁ u₂ v₂ : ℝ) (hlam : lam ∈ Set.Icc (0:ℝ) 1)
    (hu₁ : u₁ ∈ Set.Icc (0:ℝ) 1) (hv₁ : v₁ ∈ Set.Icc (0:ℝ) 1)
    (hu₂ : u₂ ∈ Set.Icc (0:ℝ) 1) (hv₂ : v₂ ∈ Set.Icc (0:ℝ) 1) :
    binRegret (fun x₁ _ => x₁) θ₁ θ₂ lam u₁ v₁ u₂ v₂ ≤ lam * (1 - lam) * (θ₂ - θ₁) ^ 2 := by sorry
end PriorAgnosticAgg
