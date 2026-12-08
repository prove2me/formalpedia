-- Prove2me | Theorems.hex_ce.hex_e5.Thm_BOLDSelect_Balance_root_asymptotics_bernoulli
-- name    : BOLDSelect.Balance.root_asymptotics_bernoulli
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T18:41:22.30403+00:00
-- url     : https://prove2.me/theorems/cee544d6-c1b3-5a17-8f0f-17f58756ff1f
-- title:
--   Bernoulli: the solution of (10) is pulled to the heavily sampled mean; the frozen rate stays positive
-- statement:
--   For Bernoulli outputs, the solution of (10) is pulled to the sample mean of a heavily sampled alternative, while the rate of a frozen alternative at that point stays bounded away from zero.
--
--   Let every alternative have Bernoulli outputs, so that $I(u;\theta)=K(u,\theta)=u\log\frac u\theta+(1-u)\log\frac{1-u}{1-\theta}$ is the Bernoulli Kullback–Leibler divergence. Fix two alternatives $z,y$. Suppose $z$ has been sampled a fixed number $K$ of times, with frozen sample mean $p\in(0,1)$, while $y$ is sampled infinitely often:
--
--   1. $N^n_z=K$ and $\theta^n_z=p$ for all $n$;
--   2. $N^n_y\to\infty$ and $\theta^n_y\to\mu_y\in(0,1)$, with $\mu_y\ne p$.
--
--   Let $u^n$ be the solution of (10) for the pair $(z,y)$. Then
--
--   $$
--   u^n-\theta^n_y\to0,
--   $$
--
--   and there is $c>0$ such that $I_z(u^n;p)\ge c$ for all large $n$.
--
--   This is the situation in the consistency argument of the paper (Section 4, proof of Theorem 1). An alternative sampled only finitely often has a frozen sample mean, and its rate at the solution of (10) stays bounded below. As a result, $\Gamma^n$ against it grows linearly in the sample size of the heavily sampled alternative. It is the Bernoulli case of the platform's general result `root_asymptotics`, which needs a parameter-space hypothesis that Bernoulli outputs do not satisfy.
--
--   **Formalization Note** $u^n$ is `root Fam (N n) (θ n) z y`, and the rate is read through `(rateI Fam z u p).toReal`. The case $K=0$ is allowed. The family is the two-point law $(1-\theta)\delta_0+\theta\delta_1$, with $\theta$ clamped to $[0,1]$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 3, p. 3372, eq. (10); Section 4, pp. 3373-3374, proof of Theorem 1 (an alternative sampled finitely often has a frozen sample mean); Bernoulli family

import Theorems.hex_82.hex_af.Thm_BOLDSelect_Balance_rateI_bernoulli
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem root_asymptotics_bernoulli {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (N : ℕ → Fin M → ℕ) (θ : ℕ → Fin M → ℝ) (z y : Fin M) (p μy : ℝ) (hp : 0 < p ∧ p < 1)
    (hμy : 0 < μy ∧ μy < 1) (hne : p ≠ μy) (K : ℕ) (hK : ∀ n, N n z = K) (hθz : ∀ n, θ n z = p)
    (hN : Tendsto (fun n => N n y) atTop atTop)
    (hθy : Tendsto (fun n => θ n y) atTop (𝓝 μy)) :
    Tendsto (fun n => root Fam (N n) (θ n) z y - θ n y) atTop (𝓝 0) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ (rateI Fam z (root Fam (N n) (θ n) z y) p).toReal := by sorry

end BOLDSelect.Balance
