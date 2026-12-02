-- Prove2me | Theorems.hex_50.hex_44.Thm_SmoothAmbEq_Gaussian_posterior_gaussian_conjugacy
-- name    : SmoothAmbEq.Gaussian.posterior_gaussian_conjugacy
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T14:44:23.316259+00:00
-- url     : https://prove2.me/theorems/5044ca01-b45e-5ef1-af25-570b7d6a7428
-- title:
--   Gaussian prior: the posterior of Z given F^S_t is N(β_t, ζ(t))
-- statement:
--   Let $Z\sim F_0=N(\beta_0,\sigma_0^2)$ be the Gaussian prior of the unknown drift, with $\sigma,\sigma_0>0$, and let
--   $$\zeta(t)=\frac{\sigma^2\sigma_0^2}{\sigma^2+t\sigma_0^2}.$$
--   Fix $t\ge0$ and a real number $y$ (standing for the observed log-price increment $Y_t-Y_0$). Put
--   $$\beta=\zeta(t)\Big(\frac{y}{\sigma^2}+\frac t2+\frac{\beta_0}{\sigma_0^2}\Big).$$
--   Then for every function $f:\mathbb R\to\mathbb R$,
--   $$\frac{\displaystyle\int_{\mathbb R} f(z)\exp\Big(\frac{z}{\sigma^2}\Big[y+\tfrac12\sigma^2t\Big]-\frac{z^2}{2\sigma^2}t\Big)F_0(dz)}{\displaystyle\int_{\mathbb R}\exp\Big(\frac{z}{\sigma^2}\Big[y+\tfrac12\sigma^2t\Big]-\frac{z^2}{2\sigma^2}t\Big)F_0(dz)}=\int_{\mathbb R} f(z)\,N\big(\beta,\zeta(t)\big)(dz).$$
--
--   The left side is the Bayes-rule expression (A.1) for $\mathbf E[f(Z)\mid\mathcal F^S_t]$ from Proposition A.1. The identity says that under a Gaussian prior the posterior of $Z$ given $\mathcal F^S_t$ is $N(\beta_t,\zeta(t))$ with $\beta_t=\zeta(t)\{(Y_t-Y_0)/\sigma^2+t/2+\beta_0/\sigma_0^2\}$, as stated in §5.1. This is the conjugacy fact behind the posterior law $N(\beta,\zeta(t))$ used in the definition of the equilibrium objective $J$.
--
--   **Formalization Note** Integrals are Bochner integrals, so the identity holds for every $f$; for $f$ that is not integrable both sides are $0$. The posterior law is `posterior M t β = gaussianReal β (ζ t).toNNReal`.
-- source:
--   Guan, Liang, Xia, Equilibrium Portfolio Selection for Smooth Ambiguity Preferences, arXiv:2302.08181v1, Appendix A (Posterior Distribution of Z), Proposition A.1, eq. (A.1), with the Gaussian prior of §5.1, p. 14 (formulas for ζ(t) and β_t)

import Mathlib
import Definitions.hex_19.hex_27.Def_SmoothAmbEq_Gaussian_Model
import Definitions.hex_68.hex_91.Def_SmoothAmbEq_Gaussian_InsideSystem
import Definitions.hex_60.hex_fe.Def_SmoothAmbEq_Gaussian_Equilibrium

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace SmoothAmbEq.Gaussian

/-- Proposition A.1 (eq. (A.1), Appendix A) specialised to the Gaussian prior `Z ~ N(β₀, σ₀²)` of §5.1
(p. 14): the Bayes-rule ratio of prior integrals equals the integral against the Gaussian posterior
`N(β_t, ζ(t))` with `β_t = ζ(t) ((Y_t - Y_0)/σ² + t/2 + β₀/σ₀²)`. Here `y` plays the role of
`Y_t - Y_0`. -/
theorem posterior_gaussian_conjugacy (M : Model) {t : ℝ} (ht : 0 ≤ t) (y : ℝ) (f : ℝ → ℝ) :
    (∫ z, f z * Real.exp (z / M.σ ^ 2 * (y + 1 / 2 * M.σ ^ 2 * t) - z ^ 2 / (2 * M.σ ^ 2) * t)
        ∂(gaussianReal M.β₀ (M.σ₀ ^ 2).toNNReal)) /
      (∫ z, Real.exp (z / M.σ ^ 2 * (y + 1 / 2 * M.σ ^ 2 * t) - z ^ 2 / (2 * M.σ ^ 2) * t)
        ∂(gaussianReal M.β₀ (M.σ₀ ^ 2).toNNReal)) =
      ∫ z, f z ∂(posterior M t (M.ζ t * (y / M.σ ^ 2 + t / 2 + M.β₀ / M.σ₀ ^ 2))) := by
  sorry

end SmoothAmbEq.Gaussian
