-- Prove2me | Theorems.hex_c7.hex_37.Thm_BOLDSelect_Balance_gammaRate_eq_zero_of_count_zero
-- name    : BOLDSelect.Balance.gammaRate_eq_zero_of_count_zero
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T20:46:37.024554+00:00
-- url     : https://prove2.me/theorems/c737c9be-6409-5f4d-b9ef-1ab0a0347440
-- title:
--   $\Gamma_{x,z}=0$ when $N_z=0$
-- statement:
--   The empirical rate $\Gamma_{x,z}$ vanishes when $z$ has not been sampled.
--
--   Let the sampling family satisfy the parameter-space convention: $\Theta_x$ are open intervals of means, each member $F_x(\theta)$ with $\theta\in\Theta_x$ is a probability measure with mean $\theta$, and the rate function $I_x(\cdot;\theta)$ is finite near every point between two admissible means. Let $N$ be any vector of sample sizes and $\theta$ any vector of plug-in means with $\theta_x\in\Theta_x$ and $\theta_z\in\Theta_z$. If $N_z=0$, then the quantity (11)
--
--   $$
--   \Gamma_{x,z}=N_x\,I_x(u_{x,z};\theta_x)+N_z\,I_z(u_{x,z};\theta_z)
--   $$
--
--   equals $0$. Here $u_{x,z}$ is the solution of (10) between $\theta_x$ and $\theta_z$ selected by the algorithm, or $\theta_x$ if (10) has no solution there.
--
--   The consistency argument for BOLD (Section 4, discussion of Theorem 1, p. 3374) compares $\Gamma^n_{x^{*,n},x}$, which grows when $x$ is sampled infinitely often, with $\Gamma^n_{x^{*,n},z}$ for an alternative $z$ that stops being sampled, which stays bounded. This lemma is the extreme case $N_z=0$: the bound is $0$. Consequently, in the minimisation (13), an alternative that has never been sampled always attains the minimum value $0$.
--
--   **Formalization Note** `gammaRate` is computed in $[0,\infty]$, with $0\cdot\infty=0$. The root $u_{x,z}$ is any solution of (10) chosen by `root`. The statement holds for every such choice, because when $N_z=0$, equation (10) forces $D_x(u;\theta_x)=0$ and convexity then gives $I_x(u;\theta_x)=0$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, root equation (10) and empirical rate (11), p. 3372; minimisation (13), p. 3372; Section 4: proof outline of Theorem 1 (Gamma^n_{x*,n,z} bounded for unsampled z), p. 3374

import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem gammaRate_eq_zero_of_count_zero {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (μ : Fin M → ℝ) (Θ : Fin M → Set ℝ)
    (a b : Fin M → ℝ) (hΘ : ParameterSpace Fam μ Θ a b) (N : Fin M → ℕ) (θ : Fin M → ℝ)
    (x z : Fin M) (hx : θ x ∈ Θ x) (hz : θ z ∈ Θ z) (hNz : N z = 0) :
    gammaRate Fam N θ x z = 0 := by sorry

end BOLDSelect.Balance
