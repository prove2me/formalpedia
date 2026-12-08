-- Prove2me | Theorems.hex_58.hex_cd.Thm_BOLDSelect_Balance_root_gaussian
-- name    : BOLDSelect.Balance.root_gaussian
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T16:26:42.432364+00:00
-- url     : https://prove2.me/theorems/58cd72d8-a352-5dbd-840d-f15399e4ef7d
-- title:
--   Normal: explicit solution of the BOLD root equation (10)
-- statement:
--   For normal sampling distributions, the solution of equation (10) is explicit: it is the precision-weighted average of the two sample means.
--
--   Let alternative $z$ have normal outputs with known variance $\lambda_z^2>0$, so that
--   $$I_z(u;\theta)=\frac{(u-\theta)^2}{2\lambda_z^2},\qquad D_z(u;\theta)=\frac{u-\theta}{\lambda_z^2}.$$
--   Let $N_x,N_y\ge1$ be sample counts and $\theta_x,\theta_y$ sample means. Then the BOLD root $u_{x,y}$, the solution in $[\theta_x\wedge\theta_y,\ \theta_x\vee\theta_y]$ of
--   $$N_xD_x(u;\theta_x)+N_yD_y(u;\theta_y)=0,\tag{10}$$
--   is
--   $$u_{x,y}=\frac{(N_x/\lambda_x^2)\,\theta_x+(N_y/\lambda_y^2)\,\theta_y}{N_x/\lambda_x^2+N_y/\lambda_y^2}.$$
--
--   Substituting this root into (11) and (12) gives the paper's explicit normal-case BOLD rule (14)–(15) (Section 3, p. 3372). The formula also shows the scale invariance noted after (10): multiplying both counts by the same factor leaves $u_{x,y}$ unchanged.
--
--   **Formalization Note** The variance $\lambda_z^2$ is the parameter `s z : ℝ≥0` of `gaussianReal`, assumed nonzero. `root Fam N θ x y` is the platform's choice of a solution of (10) in `uIcc (θ x) (θ y)`. The theorem shows that a solution exists and that every solution in the interval equals the displayed value.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 3, p. 3371-3372: equation (10) N_x D_x(u) + N_y D_y(u) = 0 and its solution u_{x,y}; explicit forms for other families (p. 3372, Chen and Ryzhov 2019a); normal family, cf. (14)-(15)

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem root_gaussian {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0)
    (hs : ∀ x, s x ≠ 0) (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x))
    (N : Fin M → ℕ) (θ : Fin M → ℝ) (x y : Fin M) (hx : 0 < N x) (hy : 0 < N y) :
    root Fam N θ x y = ((N x : ℝ) / s x * θ x + (N y : ℝ) / s y * θ y) /
      ((N x : ℝ) / s x + (N y : ℝ) / s y) := by sorry

end BOLDSelect.Balance
