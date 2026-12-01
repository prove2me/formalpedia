-- Prove2me | Theorems.hex_ab.hex_57.Thm_BOLDSelect_Balance_rateI_exponential
-- name    : BOLDSelect.Balance.rateI_exponential
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T03:51:02.913199+00:00
-- url     : https://prove2.me/theorems/ab576f9a-ce41-4782-a6c5-84a2e74720a8
-- title:
--   Rate function of the exponential distribution
-- statement:
--   The large-deviations rate function of the exponential distribution, computed from its definition as a Legendre transform.
--
--   Let every alternative have the exponential family parametrised by its mean: for $\theta>0$ the member $F(\theta)$ is the exponential distribution with mean $\theta$ (rate $1/\theta$). For $\theta\le0$, outside the parameter space, the member is the point mass at $\theta$. Then for every $\theta>0$ and every real $u$,
--
--   $$
--   I(u;\theta)=\sup_{\gamma\in\mathbb R}\big\{\gamma u-\log\mathbb E\,e^{\gamma W}\big\}=
--   \begin{cases}\dfrac u\theta-1-\log\dfrac u\theta, & u>0,\\[2mm] +\infty, & u\le0,\end{cases}
--   \qquad W\sim F(\theta).
--   $$
--
--   The log-moment generating function is $\log\frac{1}{1-\gamma\theta}$ for $\gamma<1/\theta$ and $+\infty$ otherwise.
--
--   The source treats general distributional families through their rate functions $I_x(u;\theta)$ (p. 3370). It notes that BOLD requires $I_x$ in closed form, and that Chen and Ryzhov (2019a) work out examples beyond the normal case (p. 3372). This theorem supplies the closed form for exponential sampling distributions, so that the BOLD quantities (10)–(13) become explicit for this family.
--
--   **Formalization Note** The family is `Fam x θ = if 0 < θ then expMeasure θ⁻¹ else dirac θ`, where `expMeasure r` is Mathlib's exponential law with rate `r`; `rateI` is the platform's Legendre transform of the log-MGF, valued in `EReal`.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §2, definition of I_x as the Fenchel-Legendre transform of Psi_x, p. 3370; remark on other distributional families, p. 3372.

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem rateI_exponential {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = if 0 < θ then expMeasure θ⁻¹ else Measure.dirac θ)
    (x : Fin M) (u θ : ℝ) (hθ : 0 < θ) :
    rateI Fam x u θ = if 0 < u then ((u / θ - 1 - Real.log (u / θ) : ℝ) : EReal) else ⊤ := by sorry

end BOLDSelect.Balance
