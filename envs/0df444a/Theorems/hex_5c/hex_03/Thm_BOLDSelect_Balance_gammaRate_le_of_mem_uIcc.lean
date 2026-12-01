-- Prove2me | Theorems.hex_5c.hex_03.Thm_BOLDSelect_Balance_gammaRate_le_of_mem_uIcc
-- name    : BOLDSelect.Balance.gammaRate_le_of_mem_uIcc
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T22:38:55.140029+00:00
-- url     : https://prove2.me/theorems/5c03437c-3598-5e5c-9b64-c132c6fbb0fa
-- title:
--   $\Gamma_{x,y}$ is the minimum of $N_xI_x+N_yI_y$ between the sample means
-- statement:
--   Let $x\ne y$ be alternatives with sample sizes $N_x,N_y$ and parameters $\theta_x,\theta_y$. Assume that $F_x(\theta_x)$ and $F_y(\theta_y)$ are probability laws with means $\theta_x,\theta_y$, and that every pair $(u,\theta_x)$, $(u,\theta_y)$ with $u$ between $\theta_x$ and $\theta_y$ lies in the corresponding effective domain. Let $u_{x,y}$ solve (10) and
--
--   $$\Gamma_{x,y}=N_x\,I_x(u_{x,y};\theta_x)+N_y\,I_y(u_{x,y};\theta_y)$$
--
--   as in (11). Then for every $v$ between $\theta_x$ and $\theta_y$,
--
--   $$\Gamma_{x,y}\le N_x\,I_x(v;\theta_x)+N_y\,I_y(v;\theta_y).$$
--
--   In other words, $\Gamma_{x,y}=\min_{v}\big(N_xI_x(v;\theta_x)+N_yI_y(v;\theta_y)\big)$ over the segment between the sample means. This is the sample-size analogue of formula (4) of the paper, where the large-deviations rate of the pairwise comparison is an infimum attained at the solution of (9). Taking $v=\theta_x$ gives $\Gamma_{x,y}\le N_y\,I_y(\theta_x;\theta_y)$. This is the bound used in the consistency proof to show that $\Gamma^n_{x^{*,n},z}$ stays bounded for an alternative $z$ sampled only finitely often.
--
--   **Formalization Note** $\Gamma$ and the rates are taken in $[0,\infty]$ as in the definition `gammaRate`; under the hypotheses all rates involved are finite. The statement holds for whichever solution of (10) `root` selects.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §2 p. 3371 formula (4) and §3 p. 3372 formula (11); used in §4 p. 3374 (discussion after Theorem 1: Γ^n_{x*,n,z} is bounded from above)

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace BOLDSelect.Balance

/-- `Γ_{x,y}` of (11) is the minimum over the segment between `θ_x` and `θ_y` of
`u ↦ N_x I_x(u;θ_x) + N_y I_y(u;θ_y)`: it is bounded by the value at any point `v` of the segment
(the analogue of (4) with sample sizes in place of proportions). -/
theorem gammaRate_le_of_mem_uIcc {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (N : Fin M → ℕ)
    (θ : Fin M → ℝ) (x y : Fin M)
    (hPx : IsProbabilityMeasure (Fam x (θ x))) (hix : Integrable id (Fam x (θ x)))
    (hmx : ∫ t, t ∂(Fam x (θ x)) = θ x)
    (hPy : IsProbabilityMeasure (Fam y (θ y))) (hiy : Integrable id (Fam y (θ y)))
    (hmy : ∫ t, t ∂(Fam y (θ y)) = θ y)
    (hdx : ∀ u ∈ uIcc (θ x) (θ y), (u, θ x) ∈ effDom Fam x)
    (hdy : ∀ u ∈ uIcc (θ x) (θ y), (u, θ y) ∈ effDom Fam y)
    (v : ℝ) (hv : v ∈ uIcc (θ x) (θ y)) :
    gammaRate Fam N θ x y ≤
      (N x : ℝ≥0∞) * rateE Fam x v (θ x) + (N y : ℝ≥0∞) * rateE Fam y v (θ y) := by sorry

end BOLDSelect.Balance
