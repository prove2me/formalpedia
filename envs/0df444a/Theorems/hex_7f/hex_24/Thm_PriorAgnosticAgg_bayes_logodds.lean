-- Prove2me | Theorems.hex_7f.hex_24.Thm_PriorAgnosticAgg_bayes_logodds
-- name    : PriorAgnosticAgg.bayes_logodds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:16:45.437062+00:00
-- url     : https://prove2.me/theorems/7f240c14-d0f2-5928-bc56-f2c41e172e8f
-- title:
--   Generalized log-odds of the Bayesian forecast add up
-- statement:
--   In the setting of eqn. (1), write $\ell(z)=\ln\frac{z-\theta_1}{\theta_2-z}$ for the generalized log-odds induced by the endpoints $\theta_1<\theta_2$. For a signal profile with positive likelihoods $\pi_i(s_i\mid\theta_1),\pi_i(s_i\mid\theta_2)>0$ and prior $\lambda\in(0,1)$, the reports $x_i$, the prior mean $\mu$ and the Bayesian forecast satisfy
--   $$\ell\big(f^{\mathrm{Bayes}}(x_1,x_2)\big)=\ell(x_1)+\ell(x_2)-\ell(\mu).$$
--
--   This is the additive log-odds representation of Section 3.1 and footnote 3. Bayesian aggregation adds the experts' log-odds and subtracts the prior log-odds once, because the prior is embedded in each report. Summing log-odds without subtracting $\ell(\mu)$ double-counts the prior, which motivates the shrinkage parameter $\alpha$ of $f_\alpha$.
-- source:
--   arXiv:2604.24517v2, Section 3.1, p. 9 (additive log-odds representation) and footnote 3

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret

namespace PriorAgnosticAgg
theorem bayes_logodds (θ₁ θ₂ lam a₁ b₁ a₂ b₂ : ℝ) (hθ : θ₁ < θ₂) (hl0 : 0 < lam) (hl1 : lam < 1)
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂) :
    Real.log ((wavg ((1 - lam) * a₁ * a₂) (lam * b₁ * b₂) θ₁ θ₂ - θ₁) /
        (θ₂ - wavg ((1 - lam) * a₁ * a₂) (lam * b₁ * b₂) θ₁ θ₂)) =
      Real.log ((wavg ((1 - lam) * a₁) (lam * b₁) θ₁ θ₂ - θ₁) / (θ₂ - wavg ((1 - lam) * a₁) (lam * b₁) θ₁ θ₂)) +
      Real.log ((wavg ((1 - lam) * a₂) (lam * b₂) θ₁ θ₂ - θ₁) / (θ₂ - wavg ((1 - lam) * a₂) (lam * b₂) θ₁ θ₂)) -
      Real.log (((1 - lam) * θ₁ + lam * θ₂ - θ₁) / (θ₂ - ((1 - lam) * θ₁ + lam * θ₂))) := by sorry
end PriorAgnosticAgg
