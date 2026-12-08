-- Prove2me | Theorems.hex_63.hex_d8.Thm_BOLDSelect_Balance_gammaRate_lt_of_ne_solution_bernoulli
-- name    : BOLDSelect.Balance.gammaRate_lt_of_ne_solution_bernoulli
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T18:26:20.068469+00:00
-- url     : https://prove2.me/theorems/63d844c5-9b31-50c2-85cd-5b23ffb824ce
-- title:
--   Bernoulli: the solution of (10) is the strict minimizer behind (11)
-- statement:
--   For Bernoulli outputs, the solution of (10) is the unique minimizer over the segment between the two sample means. Its value $\Gamma^n_{x,y}$ in (11) is strictly smaller than the weighted rate at any other point of the segment.
--
--   Let every alternative have Bernoulli outputs. The rate function is then the Bernoulli Kullback–Leibler divergence
--
--   $$
--   I(u;\theta)=K(u,\theta)=u\log\frac u\theta+(1-u)\log\frac{1-u}{1-\theta}.
--   $$
--
--   Fix two alternatives $x,y$ with sample means $\theta_x,\theta_y\in(0,1)$ and positive sample sizes $N_x,N_y$. Let $u_{x,y}$ be the solution of (10) and $\Gamma_{x,y}=N_xI_x(u_{x,y};\theta_x)+N_yI_y(u_{x,y};\theta_y)$ the rate (11). For every $v$ between $\theta_x$ and $\theta_y$ with $v\ne u_{x,y}$,
--
--   $$
--   \Gamma_{x,y}\;<\;N_x\,I_x(v;\theta_x)+N_y\,I_y(v;\theta_y).
--   $$
--
--   The paper states (p. 3371) that the infimum in (4) is achieved at a unique $u$. It also defines (11) by evaluating at the solution of (10) rather than by minimizing. This result shows that, for Bernoulli outputs, the two descriptions agree. It is the Bernoulli case of the platform's general result `gammaRate_lt_of_ne_solution`, which needs a parameter-space hypothesis that Bernoulli outputs do not satisfy.
--
--   **Formalization Note** $\Gamma_{x,y}$ is `gammaRate Fam N θ x y` in $[0,\infty]$ and the solution of (10) is `root Fam N θ x y`. The family is the two-point law $(1-\theta)\delta_0+\theta\delta_1$, with $\theta$ clamped to $[0,1]$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 2, p. 3371, eq. (4) and the remark that the infimum in (4) is achieved at a unique u; Section 3, p. 3371, eqs. (10)-(11); Bernoulli family

import Theorems.hex_82.hex_af.Thm_BOLDSelect_Balance_rateI_bernoulli
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem gammaRate_lt_of_ne_solution_bernoulli {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (N : Fin M → ℕ) (θ : Fin M → ℝ) (x y : Fin M) (hθx : 0 < θ x ∧ θ x < 1)
    (hθy : 0 < θ y ∧ θ y < 1) (hx : 0 < N x) (hy : 0 < N y)
    (v : ℝ) (hv : v ∈ uIcc (θ x) (θ y)) (hvu : v ≠ root Fam N θ x y) :
    gammaRate Fam N θ x y <
      (N x : ℝ≥0∞) * rateE Fam x v (θ x) + (N y : ℝ≥0∞) * rateE Fam y v (θ y) := by sorry

end BOLDSelect.Balance
