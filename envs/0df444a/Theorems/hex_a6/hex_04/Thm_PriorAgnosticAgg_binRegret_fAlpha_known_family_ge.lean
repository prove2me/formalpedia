-- Prove2me | Theorems.hex_a6.hex_04.Thm_PriorAgnosticAgg_binRegret_fAlpha_known_family_ge
-- name    : PriorAgnosticAgg.binRegret_fAlpha_known_family_ge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:34:36.376308+00:00
-- url     : https://prove2.me/theorems/a6046e58-ba1d-5a02-ad50-5ca1dac94bbe
-- title:
--   One known-state CI instance gives every $f_\alpha$, $\alpha\in[0,1]$, regret at least $0.02259$
-- statement:
--   **One known-state instance that defeats every log-odds aggregator with $\alpha\in[0,1]$.** Let $f_\alpha$ be the log-odds aggregation function of Definition 3.1, $\operatorname{logit} f_\alpha(x_1,x_2)=\alpha(\operatorname{logit}x_1+\operatorname{logit}x_2)$. Write $\mathrm{binRegret}(f;\theta_1,\theta_2,\lambda,u_1,v_1,u_2,v_2)$ for the regret of $f$ on the conditionally independent binary-signal structure with states $\theta_1<\theta_2$, prior $\Pr[\theta=\theta_2]=\lambda$, and signal probabilities $u_i=\Pr[s_i=s_H\mid\theta_1]$, $v_i=\Pr[s_i=s_H\mid\theta_2]$.
--
--   There exist $\lambda,u,v\in[0,1]$ such that, on the known state space $\Theta=\{0,1\}$ with expert 2 uninformative ($u_2=v_2=1$),
--   $$\mathrm{binRegret}\bigl(f_\alpha;\,0,1,\lambda,u,v,1,1\bigr)\ \ge\ \frac{2259}{100000}=0.02259\qquad\text{for every }\alpha\in[0,1].$$
--
--   The witness has $\lambda=\tfrac{1000}{1229}\approx0.8137$, $u\approx0.00798$ and $v\approx0.94278$. Expert 2 always reports the prior $\lambda$, and expert 1's two reports are chosen so that the combined odds $\frac{1-x_1}{x_1}\cdot\frac{1-\lambda}{\lambda}$ equal $(10/11)^{81}$ after a high signal and $10/11$ after a low one. Since the Bayesian forecast equals expert 1's report, the aggregator is penalized for any deviation from $x_1$: a large $\alpha$ overshoots after the low signal and a small $\alpha$ undershoots after the high one. The minimum over $\alpha$ is about $0.0225984$, attained near $\alpha\approx0.517$, essentially the parameter $0.5168$ of Proposition 3.5.
--
--   This is the known-state counterpart of the lower-bound side of Figure 2. Proposition 3.5 shows that $\alpha=0.5168$ achieves regret at most $0.022599$, so this one instance already pins the best achievable worst-case regret of the family to within $10^{-5}$.
--
--   **Formalization Note** `binRegret` is the platform's closed form for binary-signal structures; $u_2=v_2=1$ makes expert 2's signal constant.
-- source:
--   arXiv:2604.24517v2, Definition 3.1, Proposition 3.5 and Figure 2 (known state space {0,1}); Arieli et al. (2018) bound (5√5−11)/8 quoted in Section 1

import Mathlib
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret

namespace PriorAgnosticAgg
theorem binRegret_fAlpha_known_family_ge :
    ∃ lam u v : ℝ, lam ∈ Set.Icc (0:ℝ) 1 ∧ u ∈ Set.Icc (0:ℝ) 1 ∧ v ∈ Set.Icc (0:ℝ) 1 ∧
      ∀ α ∈ Set.Icc (0:ℝ) 1, (2259/100000:ℝ) ≤ binRegret (fAlpha α) 0 1 lam u v 1 1 := by sorry
end PriorAgnosticAgg
