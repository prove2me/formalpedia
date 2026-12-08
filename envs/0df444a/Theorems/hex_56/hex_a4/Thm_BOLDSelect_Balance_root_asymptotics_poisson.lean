-- Prove2me | Theorems.hex_56.hex_a4.Thm_BOLDSelect_Balance_root_asymptotics_poisson
-- name    : BOLDSelect.Balance.root_asymptotics_poisson
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T18:40:58.568987+00:00
-- url     : https://prove2.me/theorems/56a43483-b35e-552f-bf44-6dd52c10ffb8
-- title:
--   Poisson: the solution of (10) is pulled to the heavily sampled mean; the frozen rate stays positive
-- statement:
--   For Poisson outputs, the solution of (10) is pulled to the sample mean of a heavily sampled alternative, while the rate of a frozen alternative at that point stays bounded away from zero.
--
--   Let every alternative have Poisson outputs, so that $I(u;\theta)=u\log(u/\theta)-u+\theta$ for $u,\theta>0$. Fix two alternatives $z,y$. Suppose $z$ has been sampled a fixed number $K$ of times, with frozen sample mean $p>0$, while $y$ is sampled infinitely often:
--
--   1. $N^n_z=K$ and $\theta^n_z=p$ for all $n$;
--   2. $N^n_y\to\infty$ and $\theta^n_y\to\mu_y>0$, with $\mu_y\ne p$.
--
--   Let $u^n$ be the solution of (10) for the pair $(z,y)$. Then
--
--   $$
--   u^n-\theta^n_y\to0,
--   $$
--
--   and there is $c>0$ such that $I_z(u^n;p)\ge c$ for all large $n$.
--
--   This is the situation in the consistency argument of the paper (Section 4, proof of Theorem 1). An alternative sampled only finitely often has a frozen sample mean, and its rate at the solution of (10) stays bounded below. As a result, $\Gamma^n$ against it grows linearly in the sample size of the heavily sampled alternative. It is the Poisson case of the platform's general result `root_asymptotics`, which needs a parameter-space hypothesis that Poisson outputs do not satisfy.
--
--   **Formalization Note** $u^n$ is `root Fam (N n) (θ n) z y`, and the rate is read through `(rateI Fam z u p).toReal`. The case $K=0$ is allowed. The family is $\theta\mapsto\mathrm{Poisson}(\theta)$, pushed forward to $\mathbb R$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 3, p. 3372, eq. (10); Section 4, pp. 3373-3374, proof of Theorem 1 (an alternative sampled finitely often has a frozen sample mean); Poisson family

import Theorems.hex_8d.hex_31.Thm_BOLDSelect_Balance_rateI_poisson
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem root_asymptotics_poisson {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (N : ℕ → Fin M → ℕ) (θ : ℕ → Fin M → ℝ) (z y : Fin M) (p μy : ℝ) (hp : 0 < p)
    (hμy : 0 < μy) (hne : p ≠ μy) (K : ℕ) (hK : ∀ n, N n z = K) (hθz : ∀ n, θ n z = p)
    (hN : Tendsto (fun n => N n y) atTop atTop)
    (hθy : Tendsto (fun n => θ n y) atTop (𝓝 μy)) :
    Tendsto (fun n => root Fam (N n) (θ n) z y - θ n y) atTop (𝓝 0) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ (rateI Fam z (root Fam (N n) (θ n) z y) p).toReal := by sorry

end BOLDSelect.Balance
