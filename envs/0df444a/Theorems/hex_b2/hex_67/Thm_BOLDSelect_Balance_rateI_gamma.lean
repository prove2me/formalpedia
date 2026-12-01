-- Prove2me | Theorems.hex_b2.hex_67.Thm_BOLDSelect_Balance_rateI_gamma
-- name    : BOLDSelect.Balance.rateI_gamma
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T04:17:00.658156+00:00
-- url     : https://prove2.me/theorems/b267c564-7076-5f39-86c8-767d40a1b2fa
-- title:
--   Rate function of the gamma distribution with known shape
-- statement:
--   The large-deviations rate function of the gamma distribution with known shape, computed from its definition as a Legendre transform.
--
--   Fix for each alternative $x$ a shape parameter $k_x>0$, and parametrise the gamma family by its mean. For $\theta>0$ the member $F_x(\theta)$ is the gamma distribution with shape $k_x$ and rate $k_x/\theta$, so its mean is $\theta$. For $\theta\le0$, outside the parameter space, the member is the point mass at $\theta$. Then for every $\theta>0$ and every real $u$,
--
--   $$
--   I_x(u;\theta)=\sup_{\gamma\in\mathbb R}\big\{\gamma u-\log\mathbb E\,e^{\gamma W}\big\}=
--   \begin{cases}k_x\left(\dfrac u\theta-1-\log\dfrac u\theta\right), & u>0,\\[2mm] +\infty, & u\le0,\end{cases}
--   \qquad W\sim F_x(\theta).
--   $$
--
--   The log-moment generating function is $k_x\log\frac{1}{1-\gamma\theta/k_x}$ for $\gamma<k_x/\theta$ and $+\infty$ otherwise.
--
--   The source treats general distributional families through their rate functions $I_x(u;\theta)$ (p. 3370). It notes that BOLD requires $I_x$ in closed form, and that one should derive $I_x$ for each family to make (12)–(13) explicit (p. 3372). This theorem supplies that closed form for gamma sampling distributions with known shapes. The exponential family is the case $k_x=1$; the rate scales linearly in the shape, as for the sum of $k_x$ independent exponential observations.
--
--   **Formalization Note** The family is `Fam x θ = if 0 < θ then gammaMeasure (k x) (k x / θ) else dirac θ`, using Mathlib's `gammaMeasure a r` with shape `a` and rate `r`; `rateI` is the platform's Legendre transform of the log-MGF, valued in `EReal`.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §2, definition of I_x as the Fenchel-Legendre transform of Psi_x, p. 3370; remark on deriving I_x for other distributional families, p. 3372.

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem rateI_gamma {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (k : Fin M → ℝ) (hk : ∀ x, 0 < k x)
    (hFam : ∀ x θ, Fam x θ = if 0 < θ then gammaMeasure (k x) (k x / θ) else Measure.dirac θ)
    (x : Fin M) (u θ : ℝ) (hθ : 0 < θ) :
    rateI Fam x u θ =
      if 0 < u then ((k x * (u / θ - 1 - Real.log (u / θ)) : ℝ) : EReal) else ⊤ := by sorry

end BOLDSelect.Balance
