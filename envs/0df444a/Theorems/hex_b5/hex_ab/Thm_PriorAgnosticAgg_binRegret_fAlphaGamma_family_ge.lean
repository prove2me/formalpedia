-- Prove2me | Theorems.hex_b5.hex_ab.Thm_PriorAgnosticAgg_binRegret_fAlphaGamma_family_ge
-- name    : PriorAgnosticAgg.binRegret_fAlphaGamma_family_ge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:22:10.35808+00:00
-- url     : https://prove2.me/theorems/b5ab2a14-18e8-5301-9710-fd20d9be7a75
-- title:
--   One instance with $\mu=\tfrac12$ gives every $f_{\alpha,\gamma}$ regret at least $0.02276$
-- statement:
--   **One instance with prior mean $\tfrac12$ defeats every generalized log-odds aggregator.** Let $f^{\mu}_{\alpha,\gamma}$ be the generalized log-odds aggregation function of Definition 5.2,
--   $$\operatorname{logit}f^{\mu}_{\alpha,\gamma}(x_1,x_2)=\alpha\operatorname{logit}x_1+\alpha\operatorname{logit}x_2-\gamma\operatorname{logit}\mu,$$
--   evaluated at the true prior mean $\mu$. Write $\mathrm{binRegret}(f;\theta_1,\theta_2,\lambda,u_1,v_1,u_2,v_2)$ for the regret of $f$ on the conditionally independent binary-signal structure with states $\theta_1\le\theta_2$, prior $\Pr[\theta=\theta_2]=\lambda$, and $u_i=\Pr[s_i=s_H\mid\theta_1]$, $v_i=\Pr[s_i=s_H\mid\theta_2]$.
--
--   There exist $\theta_2,\lambda,v\in[0,1]$ with prior mean $\mu=(1-\lambda)\cdot0+\lambda\theta_2=\tfrac12$ such that, for two identical experts with $u=0$ and this $v$,
--   $$\mathrm{binRegret}\bigl(f^{1/2}_{\alpha,\gamma};\,0,\theta_2,\lambda,0,v,0,v\bigr)\ \ge\ \frac{2276}{100000}=0.02276\qquad\text{for every }\alpha\in[0,1]\text{ and every }\gamma\in\mathbb R .$$
--
--   The witness is a rational version of the worst-case configuration reported in the proof of Proposition 5.3, which has $\theta_1=0$, $\theta_2=0.79570$, $\mu=0.49908$ and reports $0.18165$ and $0.79570$. Here
--   $$\theta_2=\frac{1}{1+(48/55)^{10}}\approx0.79597,\qquad\lambda=\frac{1}{2\theta_2},$$
--   and $v\approx0.82352$ is chosen so that a low signal yields the report $\frac1{1+(55/48)^{11}}\approx0.18281$. A high signal reveals $\theta_2$. Because the prior mean is exactly $\tfrac12$, the term $\gamma\operatorname{logit}\mu$ vanishes, so the bound holds uniformly in $\gamma$. As a function of $\alpha$, the regret has minimum $\approx0.0227626$ near $\alpha\approx0.655$.
--
--   **Formalization Note** The instance parameters are exact rationals given in the proof. The prior-mean identity is part of the statement so that the aggregator's argument $(1-\lambda)\theta_1+\lambda\theta_2$ matches the known-marginal setting.
-- source:
--   arXiv:2604.24517v2, Definition 5.2, Proposition 5.3 and the worst-case configuration reported in its proof (Section 5.1)

import Mathlib
import Definitions.hex_d9.hex_e1.Def_PriorAgnosticAgg_fAlphaGamma
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret

namespace PriorAgnosticAgg
theorem binRegret_fAlphaGamma_family_ge :
    ∃ θ₂ lam v : ℝ, 0 ≤ θ₂ ∧ θ₂ ≤ 1 ∧ lam ∈ Set.Icc (0:ℝ) 1 ∧ v ∈ Set.Icc (0:ℝ) 1 ∧
      (1 - lam) * 0 + lam * θ₂ = 1 / 2 ∧
      ∀ α ∈ Set.Icc (0:ℝ) 1, ∀ γ : ℝ,
        (569/25000:ℝ) ≤ binRegret (fAlphaGamma α γ ((1 - lam) * 0 + lam * θ₂)) 0 θ₂ lam 0 v 0 v := by sorry
end PriorAgnosticAgg
