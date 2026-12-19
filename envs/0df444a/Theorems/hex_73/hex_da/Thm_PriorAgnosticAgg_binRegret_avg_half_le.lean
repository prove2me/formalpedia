-- Prove2me | Theorems.hex_73.hex_da.Thm_PriorAgnosticAgg_binRegret_avg_half_le
-- name    : PriorAgnosticAgg.binRegret_avg_half_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:40:34.102267+00:00
-- url     : https://prove2.me/theorems/73daf95c-e04e-5aa7-8806-d16c90f03ac2
-- title:
--   Simple averaging under a uniform prior: $L\le(\theta_2-\theta_1)^2/16$
-- statement:
--   **Simple averaging loses at most $(\theta_2-\theta_1)^2/16$ under a uniform prior.** Consider the binary-signal conditionally independent structures of the proof of Theorem 3.2: state space $\Theta=\{\theta_1,\theta_2\}$, prior $\Pr[\theta=\theta_2]=\tfrac12$, and two experts with binary signals, where expert $i$ sees the signal `true` with probability $u_i$ in state $\theta_1$ and $v_i$ in state $\theta_2$. Each expert reports $x_i=\mathbb E[\theta\mid s_i]$. Let $L$ be the expected squared distance between the simple average $\tfrac{x_1+x_2}{2}$ and the omniscient forecast $\mathbb E[\theta\mid s_1,s_2]$. Then, for all $u_1,v_1,u_2,v_2\in[0,1]$,
--   $$L\Bigl(\tfrac{x_1+x_2}{2}\Bigr)\ \le\ \frac{(\theta_2-\theta_1)^2}{16}\ \le\ \frac1{16}.$$
--
--   Tables 2 and 4 of the paper report the worst-case regret $0.0625=\tfrac1{16}$ for simple averaging. The bound is attained, for example with $\Theta=\{0,1\}$, one perfectly informed expert and one uninformed expert ([the matching instance](p2m:theorem/445f31dd-db61-5a0c-b93e-7222c4080349)). This theorem proves the upper half of that table entry on every binary-signal structure with uniform prior. Numerically the uniform prior is the worst case, but non-uniform priors are not covered here.
--
--   **Formalization Note** `binRegret f θ₁ θ₂ λ u₁ v₁ u₂ v₂` is the platform's explicit regret formula for binary signals (the sum over the four signal profiles). Here the prior is $\lambda=\tfrac12$ and $f(x_1,x_2)=(x_1+x_2)/2$.
-- source:
--   arXiv:2604.24517v2, Table 2 and Table 4 (Simple Averaging, worst-case regret 0.0625); proof of Theorem 3.2 (binary-signal regret L(f | Θ, π))

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret

namespace PriorAgnosticAgg
theorem binRegret_avg_half_le (θ₁ θ₂ u₁ v₁ u₂ v₂ : ℝ)
    (hu₁ : u₁ ∈ Set.Icc (0:ℝ) 1) (hv₁ : v₁ ∈ Set.Icc (0:ℝ) 1)
    (hu₂ : u₂ ∈ Set.Icc (0:ℝ) 1) (hv₂ : v₂ ∈ Set.Icc (0:ℝ) 1) :
    binRegret (fun x₁ x₂ => (x₁ + x₂) / 2) θ₁ θ₂ (1/2) u₁ v₁ u₂ v₂ ≤ (θ₂ - θ₁) ^ 2 / 16 := by sorry
end PriorAgnosticAgg
