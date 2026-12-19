-- Prove2me | Theorems.hex_d4.hex_40.Thm_PriorAgnosticAgg_binRegret_fAlpha_family_sharp_ge
-- name    : PriorAgnosticAgg.binRegret_fAlpha_family_sharp_ge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:08:15.57262+00:00
-- url     : https://prove2.me/theorems/d440d090-75bc-50fd-b173-ff06b56c5205
-- title:
--   One CI instance gives every $f_\alpha$, $\alpha\in[0,1]$, regret at least $0.02551$
-- statement:
--   **A near-worst-case instance for every log-odds aggregator with $\alpha\in[0,1]$.** Let $f_\alpha$ be the log-odds aggregation function of Definition 3.1, $\operatorname{logit} f_\alpha(x_1,x_2)=\alpha(\operatorname{logit}x_1+\operatorname{logit}x_2)$. Write $\mathrm{binRegret}(f;\theta_1,\theta_2,\lambda,u_1,v_1,u_2,v_2)$ for the regret of $f$ on the conditionally independent binary-signal structure with states $\theta_1\le\theta_2$, prior $\Pr[\theta=\theta_2]=\lambda$, and $u_i=\Pr[s_i=s_H\mid\theta_1]$, $v_i=\Pr[s_i=s_H\mid\theta_2]$.
--
--   There exist $\theta_1\in[0,1]$ and $\lambda,u\in[0,1]$ such that, with $\theta_2=1$ and two identical experts ($u_1=u_2=u$, $v_1=v_2=1$),
--   $$\mathrm{binRegret}\bigl(f_\alpha;\,\theta_1,1,\lambda,u,1,u,1\bigr)\ \ge\ \frac{2551}{100000}=0.02551\qquad\text{for every }\alpha\in[0,1].$$
--
--   The witness is a rational approximation of the worst-case configuration reported after Theorem 3.2 ($\theta_1\approx0.21097$, $\theta_2=1$, reports $x^\dagger\approx0.21097$ and $x^\ddagger\approx0.87002$). Here
--   $$\theta_1=\frac{1}{1+(22/19)^9}\approx0.21091,\qquad\lambda=\frac{25}{44},$$
--   and $u\approx0.25821$ is chosen so that a high signal yields the report $x^\ddagger=\frac1{1+(19/22)^{13}}\approx0.87055$. A low signal reveals the state $\theta_1$, so it yields the report $x^\dagger=\theta_1$. As a function of $\alpha$, the regret on this one instance has minimum $\approx0.0255114$, attained near $\alpha\approx0.5835$.
--
--   This is the rigorous lower-bound counterpart of Figure 1: one instance forces every $f_\alpha$, $\alpha\in[0,1]$, to have worst-case regret at least $0.02551$, while Theorem 3.2 gives $0.025512$ for $\alpha=0.585$.
--
--   **Formalization Note** The instance parameters are exact rationals given in the proof; `binRegret` is the platform's closed form for binary-signal structures.
-- source:
--   arXiv:2604.24517v2, Definition 3.1, Theorem 3.2 and the worst-case configuration reported in its proof, Figure 1

import Mathlib
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret

namespace PriorAgnosticAgg
theorem binRegret_fAlpha_family_sharp_ge :
    ∃ θ₁ lam u : ℝ, 0 ≤ θ₁ ∧ θ₁ ≤ 1 ∧ lam ∈ Set.Icc (0:ℝ) 1 ∧ u ∈ Set.Icc (0:ℝ) 1 ∧
      ∀ α ∈ Set.Icc (0:ℝ) 1, (2551/100000:ℝ) ≤ binRegret (fAlpha α) θ₁ 1 lam u 1 u 1 := by sorry
end PriorAgnosticAgg
