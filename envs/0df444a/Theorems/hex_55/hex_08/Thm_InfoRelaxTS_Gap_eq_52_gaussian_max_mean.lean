-- Prove2me | Theorems.hex_55.hex_08.Thm_InfoRelaxTS_Gap_eq_52_gaussian_max_mean
-- name    : InfoRelaxTS.Gap.eq_52_gaussian_max_mean
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T16:02:38.132938+00:00
-- url     : https://prove2.me/theorems/5508e901-fbce-5708-99f3-b899a58b27d8
-- title:
--   Eq. (52): $\mathbb E_{\mu\sim N(m,\nu^2)}[\max(\mu,\lambda)] = m+(\lambda-m)\Phi(\frac{\lambda-m}{\nu})+\nu\varphi(\frac{\lambda-m}{\nu})$
-- statement:
--   This is equation (52) of Min, Maglaras and Moallemi: the closed form of the expected value of the maximum of a Gaussian mean reward and a deterministic outside option. In the paper it makes the single-armed approximate value $\Gamma^\lambda_n$ used by the IRS.Index policy computable without numerical integration.
--
--   Let $m\in\mathbb R$, let $\nu>0$, and let $\lambda\in\mathbb R$ be the reward of the deterministic outside option. Write $\Phi$ and $\varphi$ for the cumulative distribution function and the density of the standard normal distribution. If $\mu\sim\mathcal N(m,\nu^2)$, then
--
--   $$
--   \mathbb E_{\mu\sim\mathcal N(m,\nu^2)}\bigl[\max(\mu,\lambda)\bigr] = m + (\lambda-m)\,\Phi\!\Bigl(\frac{\lambda-m}{\nu}\Bigr) + \nu\,\varphi\!\Bigl(\frac{\lambda-m}{\nu}\Bigr).
--   $$
--
--   Here $\nu$ is the standard deviation of the posterior mean reward, as in the paper's notation $\mathcal N(m,\nu^2)$. The identity is the Gaussian case of the expected payoff of a call-type option, and it gives the value of keeping the outside option $\lambda$ against a normally distributed arm.
--
--   **Formalization Note** The law $\mathcal N(m,\nu^2)$ is Mathlib's `gaussianReal m (ν^2)`, $\Phi$ is `cdf (gaussianReal 0 1)`, and $\varphi$ is `gaussianPDFReal 0 1`. The variable $\lambda$ is named `lam` because `λ` is reserved in Lean. The hypothesis $\nu>0$ is needed because the formula divides by $\nu$.
-- source:
--   Min, Maglaras, Moallemi, Thompson Sampling with Information Relaxation Penalties, arXiv:1902.04251v2, Section 3.5 (single-armed bandit / IRS.Index), p. 23, eq. (52)

import Mathlib

open MeasureTheory ProbabilityTheory

namespace InfoRelaxTS.Gap

theorem eq_52_gaussian_max_mean (m lam ν : ℝ) (hν : 0 < ν) :
    ∫ x, max x lam ∂ProbabilityTheory.gaussianReal m (ν ^ 2).toNNReal =
      m + (lam - m) * ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) ((lam - m) / ν)
        + ν * ProbabilityTheory.gaussianPDFReal 0 1 ((lam - m) / ν) := by sorry

end InfoRelaxTS.Gap
