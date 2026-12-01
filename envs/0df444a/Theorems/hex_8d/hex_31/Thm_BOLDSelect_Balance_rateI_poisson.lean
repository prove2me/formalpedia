-- Prove2me | Theorems.hex_8d.hex_31.Thm_BOLDSelect_Balance_rateI_poisson
-- name    : BOLDSelect.Balance.rateI_poisson
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T04:30:54.508694+00:00
-- url     : https://prove2.me/theorems/8d318afb-54b4-5883-a2a9-d284d5b11afe
-- title:
--   Rate function of the Poisson distribution
-- statement:
--   The large-deviations rate function of the Poisson distribution, computed from its definition as a Legendre transform.
--
--   For $\theta>0$ let $F(\theta)$ be the Poisson distribution with mean $\theta$, viewed as a law on $\mathbb R$. For $\theta\le0$, outside the parameter space, the member is the point mass at $\theta$. Then for every $\theta>0$ and every real $u$,
--
--   $$
--   I(u;\theta)=\sup_{\gamma\in\mathbb R}\big\{\gamma u-\log\mathbb E\,e^{\gamma W}\big\}=
--   \begin{cases}u\log\dfrac u\theta-u+\theta, & u>0,\\[1mm] \theta, & u=0,\\[1mm] +\infty, & u<0,\end{cases}
--   \qquad W\sim F(\theta).
--   $$
--
--   The log-moment generating function is $\theta(e^\gamma-1)$ for every real $\gamma$.
--
--   The source requires the rate functions $I_x(u;\theta)$ in closed form to run BOLD, and notes that one should derive $I_x$ for each distributional family to make (12)–(13) explicit (p. 3372). This theorem supplies the closed form for Poisson sampling distributions. The value at $u=0$ is a supremum that is not attained (it is approached as $\gamma\to-\infty$), and the rate is finite but not differentiable from the left there.
--
--   **Formalization Note** The family is `Fam x θ = if 0 < θ then (poissonMeasure θ.toNNReal).map Nat.cast else dirac θ`, using Mathlib's Poisson measure on ℕ pushed forward to ℝ; `rateI` is the platform's Legendre transform of the log-MGF, valued in `EReal`.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §2, definition of I_x as the Fenchel-Legendre transform of Psi_x, p. 3370; remark on deriving I_x for other distributional families, p. 3372.

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem rateI_poisson {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (x : Fin M) (u θ : ℝ) (hθ : 0 < θ) :
    rateI Fam x u θ =
      if 0 < u then ((u * Real.log (u / θ) - u + θ : ℝ) : EReal)
      else if u = 0 then ((θ : ℝ) : EReal) else ⊤ := by sorry

end BOLDSelect.Balance
