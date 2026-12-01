-- Prove2me | Theorems.hex_82.hex_af.Thm_BOLDSelect_Balance_rateI_bernoulli
-- name    : BOLDSelect.Balance.rateI_bernoulli
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T05:30:23.041138+00:00
-- url     : https://prove2.me/theorems/82afe534-efce-54fd-a07d-c4156754300b
-- title:
--   Rate function of the Bernoulli distribution (binary KL divergence)
-- statement:
--   The large-deviations rate function of the Bernoulli distribution is the binary Kullback–Leibler divergence.
--
--   Let every alternative have the Bernoulli family: for $\theta\in[0,1]$ the member $F(\theta)$ takes the value $1$ with probability $\theta$ and $0$ with probability $1-\theta$. Outside $[0,1]$ the parameter is clamped to the nearest endpoint. Then for all $u,\theta\in(0,1)$,
--
--   $$
--   I(u;\theta)=\sup_{\gamma\in\mathbb R}\big\{\gamma u-\log\mathbb E\,e^{\gamma W}\big\}=u\log\frac u\theta+(1-u)\log\frac{1-u}{1-\theta},\qquad W\sim F(\theta).
--   $$
--
--   The source states BOLD for general rate functions $I_x(u;\theta)$ (p. 3370) and notes that it requires them in closed form (p. 3372). This theorem supplies the closed form for Bernoulli sampling, the standard model for selecting the alternative with the highest success probability.
--
--   **Formalization Note** The family is `Fam x θ = ofReal (1 - c) • dirac 0 + ofReal c • dirac 1` with `c = max 0 (min 1 θ)`, the same convention as the platform's Bernoulli assumption theorems; `rateI` is valued in `EReal`.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §2, definition of I_x as the Fenchel-Legendre transform of Psi_x, p. 3370; remark on closed-form rate functions, p. 3372.

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace BOLDSelect.Balance

theorem rateI_bernoulli {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (x : Fin M) (u θ : ℝ) (hu : 0 < u ∧ u < 1) (hθ : 0 < θ ∧ θ < 1) :
    rateI Fam x u θ =
      ((u * Real.log (u / θ) + (1 - u) * Real.log ((1 - u) / (1 - θ)) : ℝ) : EReal) := by sorry

end BOLDSelect.Balance
