-- Prove2me | Theorems.hex_73.hex_72.Thm_PriorAgnosticAgg_RegBO_fAlpha_all_alpha_ge
-- name    : PriorAgnosticAgg.RegBO_fAlpha_all_alpha_ge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:34:43.644124+00:00
-- url     : https://prove2.me/theorems/73722f86-a455-559a-a4c6-ed1f01c8c704
-- title:
--   No log-odds aggregator is Blackwell-minimax: $R_{\mathrm{BO}}(f_\alpha)\ge0.02259>R_{\mathrm{BO}}(f_{\mathrm{pre}})$
-- statement:
--   **No log-odds aggregator is minimax-optimal on Blackwell-ordered structures.** Let $f_\alpha$ be the log-odds aggregation function of Definition 3.1, $\operatorname{logit}f_\alpha(x_1,x_2)=\alpha(\operatorname{logit}x_1+\operatorname{logit}x_2)$, and let $f_{\mathrm{pre}}$ be the precision-weighted average scheme of Arieli, Babichenko and Smorodinsky used in Corollary 4.1. Let $R_{\mathrm{BO}}(f)$ be the worst-case expected squared regret of $f$ against the omniscient Bayesian forecast. The supremum is over all state spaces $\{\theta_1\le\theta_2\}\subseteq[0,1]$, all priors and all Blackwell-ordered information structures. Let $R_{\mathrm{CI}\cap\mathrm{BO}}(f)$ be the same over structures that are moreover conditionally independent. Then
--   $$\inf_{\alpha\in\mathbb R}R_{\mathrm{CI}\cap\mathrm{BO}}(f_\alpha)\ \ge\ \frac{2259}{100000}=0.02259 .$$
--   Moreover, for every real $\alpha$,
--   $$R_{\mathrm{BO}}(f_{\mathrm{pre}})<R_{\mathrm{BO}}(f_\alpha)\qquad\text{and}\qquad R_{\mathrm{CI}\cap\mathrm{BO}}(f_{\mathrm{pre}})<R_{\mathrm{CI}\cap\mathrm{BO}}(f_\alpha).$$
--
--   Corollary 4.1 shows that $f_{\mathrm{pre}}$ attains the Blackwell-ordered minimax value $\tfrac{5\sqrt5-11}{8}\approx0.022542$. The log-odds family, which is near-optimal for conditionally independent structures (Theorem 3.2, Proposition 3.5), therefore cannot match it on Blackwell-ordered structures, for any choice of the parameter. The gap is at least $4.8\cdot10^{-5}$.
--
--   **Formalization Note** `RegBO` and `Reg f (fun I => I.IsCI ∧ I.IsBlackwellOrdered)` are the platform's worst-case regrets over the respective classes, valued in `EReal`; `fPre` is the platform definition of $f_{\mathrm{pre}}$.
-- source:
--   arXiv:2604.24517v2, Definition 3.1 (log-odds aggregator f_alpha), Proposition 3.5 and Corollary 4.1 (Blackwell-ordered minimax value (5*sqrt5-11)/8, attained by f_pre, via Arieli-Babichenko-Smorodinsky 2018, Theorem 1)

import Mathlib
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha
import Definitions.hex_21.hex_e8.Def_PriorAgnosticAgg_fPre
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegBO_fAlpha_all_alpha_ge :
    (((2259/100000 : ℝ)) : EReal) ≤
        ⨅ α : ℝ, Reg.{u} (fAlpha α) (fun I => I.IsCI ∧ I.IsBlackwellOrdered) ∧
      ∀ α : ℝ, RegBO.{u} fPre < RegBO.{u} (fAlpha α) ∧
        Reg.{u} fPre (fun I => I.IsCI ∧ I.IsBlackwellOrdered)
          < Reg.{u} (fAlpha α) (fun I => I.IsCI ∧ I.IsBlackwellOrdered) := by sorry
end PriorAgnosticAgg
