-- Prove2me | Theorems.hex_bc.hex_66.Thm_BOLDSelect_Balance_rateI_nonneg
-- name    : BOLDSelect.Balance.rateI_nonneg
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T22:02:37.315154+00:00
-- url     : https://prove2.me/theorems/bc669e45-c799-58e6-98aa-68f607892bb2
-- title:
--   The rate function is nonnegative: $I_x(u;\theta) \ge 0$
-- statement:
--   Let $F_x(\theta)$ be a probability law on $\mathbb R$, with log-moment generating function $\Psi(\gamma) = \log \mathbb E\, e^{\gamma W}$, $W \sim F_x(\theta)$, taking values in $(-\infty, +\infty]$. Its rate function is the Fenchel–Legendre transform
--
--   $$I_x(u;\theta) = \sup_{\gamma \in \mathbb R} \big(\gamma u - \Psi(\gamma)\big) \in [-\infty, +\infty].$$
--
--   Then for every $u \in \mathbb R$,
--
--   $$I_x(u;\theta) \ge 0.$$
--
--   This is the most basic property of the rate functions used throughout the BOLD analysis: the plug-in rates $I^n_x$, the ratios in the total balance condition (12) and the rescaled rates $\Gamma^n_{x,y}$ in (11) are all built from nonnegative quantities.
--
--   **Formalization Note** The rate function is `rateI`, the extended-real Legendre transform of the extended-real log-MGF; only the probability-measure property of the single law $F_x(\theta)$ is assumed.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §2 p. 3370 (definition of I_x(u;mu_x) as the Fenchel-Legendre transform of Psi_x) and §4 p. 3373 ("Assumptions 1-2 ... ensure that I_x(u;theta) has a unique zero at u = theta")

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction

open MeasureTheory
open scoped ENNReal

namespace BOLDSelect.Balance

/-- The rate function of a probability law is nonnegative (take `γ = 0` in the supremum). -/
theorem rateI_nonneg {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (x : Fin M) (u θ : ℝ)
    (hP : IsProbabilityMeasure (Fam x θ)) : 0 ≤ rateI Fam x u θ := by sorry

end BOLDSelect.Balance
