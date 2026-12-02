-- Prove2me | Theorems.hex_61.hex_47.Thm_InfoRelaxTS_Gap_eq_51_beta_max_mean
-- name    : InfoRelaxTS.Gap.eq_51_beta_max_mean
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T16:05:43.082844+00:00
-- url     : https://prove2.me/theorems/61472694-4bb6-5b63-909a-7ec193544719
-- title:
--   Eq. (51): $\mathbb E_{\mu\sim\mathrm{Beta}(\alpha,\beta)}[\max(\mu,\lambda)] = \lambda F_{\alpha,\beta}(\lambda)+\frac{\alpha}{\alpha+\beta}(1-F_{\alpha+1,\beta}(\lambda))$
-- statement:
--   This is equation (51) of Min, Maglaras and Moallemi: the closed form of the expected value of the maximum of a Beta-distributed mean reward and a deterministic outside option. In the Beta–Bernoulli bandit it makes the single-armed approximate value $\Gamma^\lambda_n$ used by the IRS.Index policy computable without numerical integration.
--
--   Let $\alpha,\beta>0$, let $\lambda\in\mathbb R$ be the reward of the deterministic outside option, and write $F^{\mathrm{beta}}_{\alpha,\beta}$ for the cumulative distribution function of the $\mathrm{Beta}(\alpha,\beta)$ distribution. Then
--
--   $$
--   \mathbb E_{\mu\sim\mathrm{Beta}(\alpha,\beta)}\bigl[\max(\mu,\lambda)\bigr] = \lambda\,F^{\mathrm{beta}}_{\alpha,\beta}(\lambda) + \frac{\alpha}{\alpha+\beta}\Bigl(1-F^{\mathrm{beta}}_{\alpha+1,\beta}(\lambda)\Bigr).
--   $$
--
--   The first term is the contribution of outcomes where the outside option is better. The second is the part of the mean $\alpha/(\alpha+\beta)$ carried by outcomes $\mu>\lambda$, expressed through the size-biased law $\mathrm{Beta}(\alpha+1,\beta)$.
--
--   **Formalization Note** $\mathrm{Beta}(\alpha,\beta)$ is Mathlib's `betaMeasure α β` (Lebesgue measure with the Beta density, a probability measure when $\alpha,\beta>0$), and $F^{\mathrm{beta}}_{\alpha,\beta}$ is `cdf (betaMeasure α β)`. The variable $\lambda$ is named `lam` because `λ` is reserved in Lean. The identity holds for every real $\lambda$, including values outside $[0,1]$.
-- source:
--   Min, Maglaras, Moallemi, Thompson Sampling with Information Relaxation Penalties, arXiv:1902.04251v2, Section 3.5 (single-armed bandit / IRS.Index), p. 23, eq. (51)

import Mathlib

open MeasureTheory ProbabilityTheory

namespace InfoRelaxTS.Gap

theorem eq_51_beta_max_mean (α β lam : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    ∫ x, max x lam ∂ProbabilityTheory.betaMeasure α β =
      lam * ProbabilityTheory.cdf (ProbabilityTheory.betaMeasure α β) lam
        + α / (α + β) * (1 - ProbabilityTheory.cdf (ProbabilityTheory.betaMeasure (α + 1) β) lam) := by sorry

end InfoRelaxTS.Gap
