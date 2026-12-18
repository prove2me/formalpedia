-- Prove2me | Theorems.hex_6d.hex_ab.Thm_PriorAgnosticAgg_binRegret_standard_bayes_known_marginal_ge
-- name    : PriorAgnosticAgg.binRegret_standard_bayes_known_marginal_ge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:55:26.170321+00:00
-- url     : https://prove2.me/theorems/6dab4d5b-a80c-5e10-8c89-f49f0e9d7810
-- title:
--   Standard Bayesian aggregator with the true prior mean has regret at least $0.0404$ (Table 6)
-- statement:
--   In the known-marginal setting the aggregator knows the true prior mean $\mu$. The Standard Bayesian aggregator of Arieli et al. (2018) substitutes this true $\mu$ into the formula
--   $$g(\mu,x_1,x_2)=\frac{x_1x_2(1-\mu)}{x_1x_2(1-\mu)+(1-x_1)(1-x_2)\mu}.$$
--
--   Consider the state space $\Theta=\{0,\tfrac{371}{1000}\}$ with prior $\Pr[\theta=\theta_2]=\lambda=\tfrac{129}{500}$, so $\mu=\lambda\theta_2$. Both experts observe the state exactly: expert 1 has $(u_1,v_1)=(0,1)$ and expert 2 has $(u_2,v_2)=(1,0)$. Then
--   $$L\big(g(\mu,\cdot,\cdot)\mid\Theta,\pi\big)\ \ge\ 0.0404 .$$
--
--   The formula $g$ is the Bayesian update only for the state space $\{0,1\}$. When $\theta_2<1$, it mis-aggregates two identical fully informed reports $x_1=x_2=\theta_2$. As a result, the worst-case regret of this baseline in the known-marginal setting is at least $0.0404$, which is far above the $0.022763$ of $f_{0.656089,0.498268}$ (Proposition 5.3). Table 6 lists the value $0.0403$; the instance gives about $0.040401$.
-- source:
--   arXiv:2604.24517v2, Section 5.1 and Table 6, p. 23 (Standard Bayesian aggregator of Arieli et al. (2018) with the true prior mean, listed worst-case regret 0.0403)

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret

namespace PriorAgnosticAgg
theorem binRegret_standard_bayes_known_marginal_ge :
    let θ₁ : ℝ := 0
    let θ₂ : ℝ := 371/1000
    let lam : ℝ := 129/500
    let μ : ℝ := (1 - lam) * θ₁ + lam * θ₂
    (404 : ℝ) / 10000 ≤ binRegret (fun x₁ x₂ =>
        x₁ * x₂ * (1 - μ) / (x₁ * x₂ * (1 - μ) + (1 - x₁) * (1 - x₂) * μ))
      θ₁ θ₂ lam 0 1 1 0 := by sorry
end PriorAgnosticAgg
