-- Prove2me | Theorems.hex_a1.hex_98.Thm_PriorAgnosticAgg_binRegret_fAlpha_zero_sup
-- name    : PriorAgnosticAgg.binRegret_fAlpha_zero_sup
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T16:16:47.295826+00:00
-- url     : https://prove2.me/theorems/a198b186-7433-579b-92de-a05e4db3beb7
-- title:
--   Figures 1–2 at $\alpha=0$: the worst-case regret of $f_0$ is exactly $1/4$
-- statement:
--   Figures 1 and 2 plot the worst-case regret of the log-odds aggregator
--   $$f_\alpha(x_1,x_2)=\frac{1}{1+\left(\frac{1-x_1}{x_1}\right)^{\alpha}\left(\frac{1-x_2}{x_2}\right)^{\alpha}}$$
--   for $\alpha\in[0,1]$, over the conditionally independent binary-signal structures of the proof of Theorem 3.2. This theorem identifies the left endpoint $\alpha=0$ exactly. There $f_0(x_1,x_2)=\tfrac12$ for all interior reports, so the aggregator ignores the experts.
--
--   Let $L(f\mid\theta_1,\theta_2,\lambda;(u_1,v_1),(u_2,v_2))$ denote the regret on the structure with states $\theta_1,\theta_2$, prior $\Pr[\theta=\theta_2]=\lambda$ and signal probabilities $u_i=\Pr[s_i=\mathrm H\mid\theta_1]$, $v_i=\Pr[s_i=\mathrm H\mid\theta_2]$. Then:
--
--   1. for all $\theta_1,\theta_2,\lambda,u_i,v_i\in[0,1]$, $L(f_0\mid\cdots)\le\tfrac14$;
--   2. for every $\varepsilon>0$ there is $u\in[0,1]$ such that, with the known state space $\{0,1\}$, the uniform prior $\lambda=\tfrac12$, and two experts with $\Pr[\mathrm H\mid0]=u$, $\Pr[\mathrm H\mid1]=1-u$,
--   $$L(f_0\mid0,1,\tfrac12;(u,1-u),(u,1-u))>\tfrac14-\varepsilon .$$
--
--   Hence the worst-case regret of $f_0$ equals $\tfrac14$, both for unknown and for known state spaces. This is the trivial value of a constant forecast $\tfrac12$, ten times the $0.025512$ achieved at $\alpha=0.585$.
--
--   **Formalization Note** $L$ is the mission's definition `binRegret`, and $f_\alpha$ is `fAlpha`. Its boundary convention sets $f_0=0$ when a report is $0$, $f_0=1$ when a report is $1$, and $\tfrac12$ for conflicting extremes. The upper bound covers these boundary cases.
-- source:
--   arXiv:2604.24517v2, Figure 1 (p. 12) and Figure 2 (p. 16): worst-case regret of f_α over α ∈ [0,1], left endpoint α = 0; f_α from Definition 3.1, p. 8; binary-signal program from the proof of Theorem 3.2, pp. 11-12

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha

namespace PriorAgnosticAgg
theorem binRegret_fAlpha_zero_sup :
    (∀ θ₁ θ₂ lam u₁ v₁ u₂ v₂ : ℝ, θ₁ ∈ Set.Icc (0:ℝ) 1 → θ₂ ∈ Set.Icc (0:ℝ) 1 →
      lam ∈ Set.Icc (0:ℝ) 1 → u₁ ∈ Set.Icc (0:ℝ) 1 → v₁ ∈ Set.Icc (0:ℝ) 1 →
      u₂ ∈ Set.Icc (0:ℝ) 1 → v₂ ∈ Set.Icc (0:ℝ) 1 →
      binRegret (fAlpha 0) θ₁ θ₂ lam u₁ v₁ u₂ v₂ ≤ 1 / 4) ∧
    (∀ ε : ℝ, 0 < ε → ∃ u ∈ Set.Icc (0:ℝ) 1,
      1 / 4 - ε < binRegret (fAlpha 0) 0 1 (1 / 2) u (1 - u) u (1 - u)) := by sorry
end PriorAgnosticAgg
