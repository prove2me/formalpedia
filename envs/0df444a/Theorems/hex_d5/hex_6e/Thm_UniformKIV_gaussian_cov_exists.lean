-- Prove2me | Theorems.hex_d5.hex_6e.Thm_UniformKIV_gaussian_cov_exists
-- name    : UniformKIV.gaussian_cov_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:05:48.872095+00:00
-- url     : https://prove2.me/theorems/d56efb00-ab64-559b-9efb-8197eb5f9229
-- title:
--   Existence of a Hilbert-space Gaussian with covariance $E\{U\otimes U^*\}$
-- statement:
--   Let $H$ be a separable real Hilbert space and let $\rho$ be a probability law on $H$ that is supported in a ball, $\|x\|\le a$ for $\rho$-almost every $x$. Then there is a centred Gaussian random element $Z$ of $H$ whose covariance operator is the second-moment operator of $\rho$,
--
--   $$\Sigma=\int_H x\otimes x^*\,d\rho(x),\qquad\text{i.e. }\langle Z,h\rangle\sim N\big(0,\langle h,\Sigma h\rangle\big)\ \text{for every }h\in H .$$
--
--   The operator $\Sigma$ is positive and trace class ($\operatorname{tr}\Sigma=E\|x\|^2\le a^2$), and a Gaussian element with this covariance is the Gaussian limit appearing in every coupling statement of the kernel ridge regression and kernel IV papers ("a Gaussian random element $Z\in H$ with covariance $\Sigma$"). A construction is $Z=\sum_k g_k\,T f_k$, where $(g_k)$ are i.i.d. standard normals, $(f_k)$ is an orthonormal basis of $L^2(\rho)$ and $Tf=\int f(x)\,x\,d\rho(x)$.
--
--   **Formalization Note.** The Gaussian law is described through its one-dimensional projections (`IsGaussianWithCov`). Boundedness is assumed only to keep the second-moment operator a Bochner integral.
-- source:
--   Singh and Vijaykumar, Kernel ridge regression inference, arXiv:2302.06578v1, https://arxiv.org/abs/2302.06578v1, Proposition B.7 (p. 28: independent Gaussians Z_i each with covariance Sigma); Lob, Singh and Vijaykumar, arXiv:2511.21603v3, Theorem 2 (p. 18: a Gaussian random element Z with covariance Sigma).

import Mathlib
import Definitions.hex_8e.hex_a1.Def_UniformKIV_Spectral
import Definitions.hex_39.hex_8e.Def_UniformKIV_Gaussian

open scoped InnerProductSpace
open MeasureTheory ProbabilityTheory UniformKIV

theorem UniformKIV.gaussian_cov_exists {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    (ρ : Measure H) [IsProbabilityMeasure ρ] (a : ℝ) (ha : ∀ᵐ x ∂ρ, ‖x‖ ≤ a) :
    ∃ ν : Measure H, IsGaussianWithCov ν (∫ x, outer x x ∂ρ) := by sorry
