-- Prove2me | Theorems.hex_d2.hex_6c.Thm_BOLDSelect_Balance_balanceSum_gaussian
-- name    : BOLDSelect.Balance.balanceSum_gaussian
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:37:58.231103+00:00
-- url     : https://prove2.me/theorems/d26c2e3e-a55c-5648-9f43-9df1d47fa65a
-- title:
--   Normal form of the total balance statistic: $\sum_{x\ne b}I_b/I_x=(\lambda_b^2/N_b^2)\sum_{x\ne b}N_x^2/\lambda_x^2$
-- statement:
--   Normal form of the total balance statistic: for normal sampling distributions, the left side of condition (12) is an explicit function of the sample sizes alone.
--
--   Let every alternative $x$ have the normal family $F_x(\theta)=\mathcal N(\theta,\lambda_x^2)$ with $\lambda_x^2>0$. Let $N=(N_x)$ be sample sizes with $N_x\ge1$ for all $x$, and $\theta=(\theta_x)$ sample means. Fix an alternative $b$ with $\theta_x\ne\theta_b$ for all $x\ne b$, and let $u_{b,x}$ be the solution of (10) between $\theta_b$ and $\theta_x$. Then
--
--   $$
--   \sum_{x\ne b}\frac{I_b(u_{b,x};\theta_b)}{I_x(u_{b,x};\theta_x)}=\frac{\lambda_b^2}{N_b^2}\sum_{x\ne b}\frac{N_x^2}{\lambda_x^2}.
--   $$
--
--   This is the computation behind the normal forms (7) of the total balance condition (5) (p. 3371) and (14) of BOLD's test (12) (p. 3372). Both say that the sum equals or exceeds $1$ exactly when $(N_b/\lambda_b)^2$ equals or is below $\sum_{x\ne b}(N_x/\lambda_x)^2$. As the source notes (p. 3375), the statistic "has no explicit dependence on the sample means", which makes the normal case more tractable.
--
--   **Formalization Note** The left side is `balanceSum`, computed in $[0,\infty]$; the identity shows it is finite and equal to `ENNReal.ofReal` of the right side. Variances are nonnegative reals `s x` with `s x ≠ 0`.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §2, normal example: rate function and condition (7), p. 3371; §3, condition (12) and its normal form (14), p. 3372; remark on the normal case, p. 3375

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem balanceSum_gaussian {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0)
    (hs : ∀ x, s x ≠ 0) (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x))
    (N : Fin M → ℕ) (θ : Fin M → ℝ) (b : Fin M) (hN : ∀ x, 0 < N x)
    (hθ : ∀ x, x ≠ b → θ x ≠ θ b) :
    balanceSum Fam N θ b = ENNReal.ofReal ((s b : ℝ) / (N b : ℝ) ^ 2 *
      ∑ x ∈ Finset.univ.erase b, (N x : ℝ) ^ 2 / s x) := by sorry

end BOLDSelect.Balance
