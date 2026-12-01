-- Prove2me | Theorems.hex_86.hex_e6.Thm_BOLDSelect_Balance_rateI_gaussian
-- name    : BOLDSelect.Balance.rateI_gaussian
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T02:02:21.87797+00:00
-- url     : https://prove2.me/theorems/86e6b1b6-e136-5efe-97d7-8d20aac70052
-- title:
--   Normal rate function $I_x(u;\theta)=(u-\theta)^2/(2\lambda_x^2)$
-- statement:
--   This is the rate function of a normal sampling family.
--
--   Let $\lambda_x^2>0$ be a variance for each alternative $x$, and let the family of alternative $x$ be the normal location family $F_x(\theta)=\mathcal N(\theta,\lambda_x^2)$. Then for all real $u$ and $\theta$ the large deviations rate function (the Fenchel–Legendre transform of the cumulant generating function $\Psi(\gamma)=\log \mathbb E\,e^{\gamma W}$, $W\sim\mathcal N(\theta,\lambda_x^2)$) is finite and equals
--
--   $$
--   I_x(u;\theta)=\sup_{\gamma\in\mathbb R}\bigl(\gamma u-\Psi(\gamma)\bigr)=\frac{(u-\theta)^2}{2\lambda_x^2}.
--   $$
--
--   This is the normal example of Section 2 of the source, from which the explicit forms (7)–(8) of the optimality conditions and (14)–(15) of the BOLD sampling rule are derived. It shows in particular that the normal family meets the standing finiteness conventions of the paper.
--
--   **Formalization Note** The family is `Fam x θ = gaussianReal θ (s x)` with variance `s x : ℝ≥0`, assumed nonzero; the rate function `rateI` is the extended-real Legendre transform of the extended-real log-moment generating function, and the identity is stated in `EReal`.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §2, normal example, p. 3371 ("Suppose that F_x is N(µ_x, λ_x^2); then, I_x(u; µ_x) = (u−µ_x)^2/(2λ_x^2)").

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem rateI_gaussian {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0)
    (hs : ∀ x, s x ≠ 0) (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x))
    (x : Fin M) (u θ : ℝ) :
    rateI Fam x u θ = (((u - θ) ^ 2 / (2 * (s x : ℝ)) : ℝ) : EReal) := by sorry

end BOLDSelect.Balance
