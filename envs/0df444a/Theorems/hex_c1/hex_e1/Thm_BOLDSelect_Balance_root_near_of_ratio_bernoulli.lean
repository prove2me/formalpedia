-- Prove2me | Theorems.hex_c1.hex_e1.Thm_BOLDSelect_Balance_root_near_of_ratio_bernoulli
-- name    : BOLDSelect.Balance.root_near_of_ratio_bernoulli
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T18:02:52.489226+00:00
-- url     : https://prove2.me/theorems/c1e1aa7e-0daa-53f0-b337-b864223d37eb
-- title:
--   Bernoulli: the root of (10) is near $\theta_y$ when $y$ is sampled $L$ times more than $x$
-- statement:
--   For Bernoulli outputs, any solution of the BOLD equation (10) lies close to $\theta_y$ once $y$ has received a large enough multiple of $x$'s samples, along any sequence of sample means converging to limits in $(0,1)$.
--
--   Let every alternative have Bernoulli outputs. Consider sample means $\theta^n_x\to\mu_x\in(0,1)$ and $\theta^n_y\to\mu_y\in(0,1)$, and let $D_z(u;\theta)=\frac{\partial}{\partial u}I_z(u;\theta)$ be the derivative of the rate function. Then for every $\varepsilon>0$ there is a constant $L>0$ with the following property. For all sufficiently large $n$, every pair of counts $A,B\in\mathbb N$ and every $u$ between $\theta^n_x$ and $\theta^n_y$ with
--   $$A\,D_x(u;\theta^n_x)+B\,D_y(u;\theta^n_y)=0,\qquad L\,A\le B,\qquad B>0,$$
--   we have
--   $$|u-\theta^n_y|\le\varepsilon .$$
--
--   In the analysis of BOLD (Section 4, pp. 3373–3375), this quantifies how the root $u_{x,y}$ of (10) is pulled toward the sample mean of the more heavily sampled alternative. It is the Bernoulli case of the platform's general result `root_near_of_ratio`, which needs a parameter-space hypothesis that Bernoulli outputs do not satisfy. Unlike the general result, no separation $\mu_x\ne\mu_y$ is needed.
--
--   **Formalization Note** $D_z$ is `rateD Fam z u θ`, the derivative in $u$ of the real-valued rate function. The family is $\theta\mapsto(1-\bar\theta)\delta_0+\bar\theta\delta_1$ with $\bar\theta$ the clamp of $\theta$ to $[0,1]$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 3, p. 3372, equation (10) N_x D_x(u;theta_x) + N_y D_y(u;theta_y) = 0 defining u_(x,y); Section 4, pp. 3373-3375, analysis of BOLD (proofs of Theorems 1-3); Bernoulli family

import Theorems.hex_82.hex_af.Thm_BOLDSelect_Balance_rateI_bernoulli
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem root_near_of_ratio_bernoulli {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (θ : ℕ → Fin M → ℝ) (x y : Fin M) (μx μy : ℝ) (hμx : 0 < μx ∧ μx < 1)
    (hμy : 0 < μy ∧ μy < 1)
    (hθx : Tendsto (fun n => θ n x) atTop (𝓝 μx))
    (hθy : Tendsto (fun n => θ n y) atTop (𝓝 μy)) (ε : ℝ) (hε : 0 < ε) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ n in atTop, ∀ (A B : ℕ) (u : ℝ), u ∈ uIcc (θ n x) (θ n y) →
      (A : ℝ) * rateD Fam x u (θ n x) + (B : ℝ) * rateD Fam y u (θ n y) = 0 →
      L * A ≤ B → 0 < B → |u - θ n y| ≤ ε := by sorry

end BOLDSelect.Balance
