-- Prove2me | Theorems.hex_94.hex_f4.Thm_PriorAgnosticAgg_binRegret_fAlpha_known_all_alpha_ge
-- name    : PriorAgnosticAgg.binRegret_fAlpha_known_all_alpha_ge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:34:37.44761+00:00
-- url     : https://prove2.me/theorems/94f484d7-6488-54e6-9888-41a4334aeceb
-- title:
--   One instance defeats every $f_\alpha$, $\alpha\in\mathbb R$: regret $\ge 0.02259$
-- statement:
--   **One known-state instance, with one uninformative expert, that defeats every log-odds aggregator.** Let $f_\alpha$ be the log-odds aggregation function of Definition 3.1, $\operatorname{logit} f_\alpha(x_1,x_2)=\alpha(\operatorname{logit}x_1+\operatorname{logit}x_2)$. Write $\mathrm{binRegret}(f;\theta_1,\theta_2,\lambda,u_1,v_1,u_2,v_2)$ for the regret of $f$ on the conditionally independent binary-signal structure with states $\theta_1\le\theta_2$, prior $\Pr[\theta=\theta_2]=\lambda$, and signal probabilities $u_i=\Pr[s_i=s_H\mid\theta_1]$, $v_i=\Pr[s_i=s_H\mid\theta_2]$.
--
--   There exist $\lambda,u,v\in[0,1]$ such that, on the state space $\Theta=\{0,1\}$ with expert 2 uninformative ($u_2=v_2=1$),
--   $$\mathrm{binRegret}\bigl(f_\alpha;\,0,1,\lambda,u,v,1,1\bigr)\ \ge\ \frac{2259}{100000}=0.02259\qquad\text{for every real }\alpha .$$
--
--   This extends [the family bound for $\alpha\in[0,1]$](p2m:theorem/a6046e58-ba1d-5a02-ad50-5ca1dac94bbe) to all real $\alpha$, using the same witness: $\lambda=\tfrac{1000}{1229}$, $u\approx0.00798$, $v\approx0.94278$. Because expert 2 is uninformative, the structure is both conditionally independent and Blackwell-ordered. The bound therefore applies to every class containing it: the known-state class of Proposition 3.5 and the Blackwell-ordered class of Corollary 4.1.
--
--   **Formalization Note** `binRegret` is the platform's closed form for binary-signal structures; $u_2=v_2=1$ makes expert 2's signal constant.
-- source:
--   arXiv:2604.24517v2, Definition 3.1 (log-odds aggregator f_alpha), Proposition 3.5 and Corollary 4.1 (Blackwell-ordered minimax value (5*sqrt5-11)/8, attained by f_pre, via Arieli-Babichenko-Smorodinsky 2018, Theorem 1)

import Mathlib
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret
universe u

namespace PriorAgnosticAgg
theorem binRegret_fAlpha_known_all_alpha_ge :
    ∃ lam u v : ℝ, lam ∈ Set.Icc (0:ℝ) 1 ∧ u ∈ Set.Icc (0:ℝ) 1 ∧ v ∈ Set.Icc (0:ℝ) 1 ∧
      ∀ α : ℝ, (2259/100000:ℝ) ≤ binRegret (fAlpha α) 0 1 lam u v 1 1 := by sorry
end PriorAgnosticAgg
