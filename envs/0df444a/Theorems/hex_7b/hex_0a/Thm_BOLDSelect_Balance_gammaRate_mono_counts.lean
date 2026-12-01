-- Prove2me | Theorems.hex_7b.hex_0a.Thm_BOLDSelect_Balance_gammaRate_mono_counts
-- name    : BOLDSelect.Balance.gammaRate_mono_counts
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T03:21:33.866227+00:00
-- url     : https://prove2.me/theorems/7b0aee39-49cc-5208-b81b-ed40269ffaf5
-- title:
--   $\Gamma_{x,y}$ is nondecreasing in the sample counts
-- statement:
--   The pairwise rate $\Gamma_{x,y}$ of equation (11) is nondecreasing in the sample counts: taking more samples of $x$ or of $y$, with the sample means held fixed, can only increase it.
--
--   Let $N,N'$ be two vectors of sample counts with
--
--   $$
--   N_x\le N'_x\qquad\text{and}\qquad N_y\le N'_y ,
--   $$
--
--   and let $\theta$ be a vector of sample means. Suppose:
--
--   1. the members $F_x(\theta_x)$ and $F_y(\theta_y)$ are probability measures, integrable with means $\theta_x$ and $\theta_y$;
--   2. every $u$ between $\theta_x$ and $\theta_y$ lies in the effective domains, i.e. $(u,\theta_x)$ for $I_x$ and $(u,\theta_y)$ for $I_y$.
--
--   Then
--
--   $$
--   \Gamma_{x,y}(N;\theta)\le\Gamma_{x,y}(N';\theta),
--   $$
--
--   where
--
--   $$
--   \Gamma_{x,y}(N;\theta)=N_xI_x(u_{x,y};\theta_x)+N_yI_y(u_{x,y};\theta_y)
--   $$
--
--   and $u_{x,y}$ is the solution of (10).
--
--   In the discussion of Theorem 1 (p. 3374), the source argues that "$\Gamma^n_{x^*,n,x}$ increases over time when both $x^{*,n}$ and $x$ are sampled infinitely often". This monotonicity in the counts is the deterministic ingredient of that claim. It reflects the fact that $\Gamma_{x,y}$ is the minimum over $u$ between the two means of $N_xI_x(u;\theta_x)+N_yI_y(u;\theta_y)$, and each summand is nondecreasing in the counts.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §3, equation (11), p. 3371, and the discussion of Theorem 1, p. 3374 ("Gamma^n_{x*,n,x} increases over time when both x*,n and x are sampled infinitely often").

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace BOLDSelect.Balance

theorem gammaRate_mono_counts {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (N N' : Fin M → ℕ)
    (θ : Fin M → ℝ) (x y : Fin M)
    (hPx : IsProbabilityMeasure (Fam x (θ x))) (hix : Integrable id (Fam x (θ x)))
    (hmx : ∫ t, t ∂(Fam x (θ x)) = θ x)
    (hPy : IsProbabilityMeasure (Fam y (θ y))) (hiy : Integrable id (Fam y (θ y)))
    (hmy : ∫ t, t ∂(Fam y (θ y)) = θ y)
    (hdx : ∀ u ∈ uIcc (θ x) (θ y), (u, θ x) ∈ effDom Fam x)
    (hdy : ∀ u ∈ uIcc (θ x) (θ y), (u, θ y) ∈ effDom Fam y)
    (hNx : N x ≤ N' x) (hNy : N y ≤ N' y) :
    gammaRate Fam N θ x y ≤ gammaRate Fam N' θ x y := by sorry

end BOLDSelect.Balance
