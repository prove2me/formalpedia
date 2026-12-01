-- Prove2me | Theorems.hex_9f.hex_d3.Thm_BOLDSelect_Balance_gammaRate_gaussian
-- name    : BOLDSelect.Balance.gammaRate_gaussian
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T02:05:34.768837+00:00
-- url     : https://prove2.me/theorems/9fd3da71-ebc4-5578-9a59-b28c936cc624
-- title:
--   Normal form of $\Gamma_{x,y}$ (the BOLD rule (15))
-- statement:
--   This is the normal-distribution form of the plug-in rate $\Gamma$ used by BOLD.
--
--   Let each alternative $x$ have the normal sampling family $F_x(\theta)=\mathcal N(\theta,\lambda_x^2)$ with $\lambda_x^2>0$. Fix a state of the algorithm: sample sizes $N_x$ and sample means $\theta_x$. For two alternatives $x,y$ with $N_x,N_y>0$, the solution $u_{x,y}$ of equation (10), $N_xD_x(u;\theta_x)+N_yD_y(u;\theta_y)=0$, is the precision-weighted mean of $\theta_x$ and $\theta_y$, and the rescaled rate (11) is
--
--   $$
--   \Gamma_{x,y}=N_xI_x(u_{x,y};\theta_x)+N_yI_y(u_{x,y};\theta_y)=\frac{(\theta_x-\theta_y)^2}{2\left(\dfrac{\lambda_x^2}{N_x}+\dfrac{\lambda_y^2}{N_y}\right)} .
--   $$
--
--   Up to the constant factor $\tfrac12$, which does not affect the minimization, this is the quantity minimized in the normal-case sampling rule (15) of the source: BOLD samples $\arg\min_{x\neq x^{*,n}}(\theta_x-\theta_{x^{*,n}})^2/(\lambda_{x^{*,n}}^2/N_{x^{*,n}}+\lambda_x^2/N_x)$ when (14) fails.
--
--   **Formalization Note** The family is `Fam x θ = gaussianReal θ (s x)` with nonzero variance `s x`; `gammaRate` takes values in $[0,\infty]$, so the right-hand side is embedded by `ENNReal.ofReal`.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §3, equations (10), (11) and (15), pp. 3371-3372 (normal example).

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem gammaRate_gaussian {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0)
    (hs : ∀ x, s x ≠ 0) (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x))
    (N : Fin M → ℕ) (θ : Fin M → ℝ) (x y : Fin M) (hx : 0 < N x) (hy : 0 < N y) :
    gammaRate Fam N θ x y = ENNReal.ofReal ((θ x - θ y) ^ 2 /
      (2 * ((s x : ℝ) / N x + (s y : ℝ) / N y))) := by sorry

end BOLDSelect.Balance
