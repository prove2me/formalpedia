-- Prove2me | Theorems.hex_c8.hex_9a.Thm_PriorAgnosticAgg_report_logodds
-- name    : PriorAgnosticAgg.report_logodds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:20:37.182576+00:00
-- url     : https://prove2.me/theorems/c89af750-578d-5456-bf9a-2ab4891cf506
-- title:
--   Each report embeds the prior log-odds (footnote 3)
-- statement:
--   Let $\theta_1<\theta_2$, let the prior be $\lambda=\Pr[\theta=\theta_2]\in(0,1)$ with prior mean $\mu=(1-\lambda)\theta_1+\lambda\theta_2$, and write $\ell(z)=\ln\frac{z-\theta_1}{\theta_2-z}$. If an expert's signal $s$ has likelihoods $\pi(s\mid\theta_1)=a>0$ and $\pi(s\mid\theta_2)=b>0$, then the expert's report $x=\mathbb E[\theta\mid s]$ satisfies
--   $$\ell(x)=\ell(\mu)+\ln\frac{\pi(s\mid\theta_2)}{\pi(s\mid\theta_1)} .$$
--
--   This decomposition is stated in footnote 3. Each report carries the prior log-odds $\ell(\mu)$ plus the signal's log-likelihood ratio. Summing two reports' log-odds therefore double-counts the prior.
-- source:
--   arXiv:2604.24517v2, footnote 3, p. 9

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret

namespace PriorAgnosticAgg
theorem report_logodds (θ₁ θ₂ lam a b : ℝ) (hθ : θ₁ < θ₂) (hl0 : 0 < lam) (hl1 : lam < 1)
    (ha : 0 < a) (hb : 0 < b) :
    Real.log ((wavg ((1 - lam) * a) (lam * b) θ₁ θ₂ - θ₁) / (θ₂ - wavg ((1 - lam) * a) (lam * b) θ₁ θ₂)) =
      Real.log (((1 - lam) * θ₁ + lam * θ₂ - θ₁) / (θ₂ - ((1 - lam) * θ₁ + lam * θ₂))) + Real.log (b / a) := by sorry
end PriorAgnosticAgg
