-- Prove2me | Theorems.hex_6a.hex_67.Thm_BOLDSelect_Balance_gammaRate_bernoulli
-- name    : BOLDSelect.Balance.gammaRate_bernoulli
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T03:18:33.520129+00:00
-- url     : https://prove2.me/theorems/6a678f83-71aa-546b-8ca6-52b75ec9525a
-- title:
--   Bernoulli case of (11): $\Gamma_{x,y}$ as a sum of binary relative entropies
-- statement:
--   For Bernoulli sampling distributions, the pairwise large-deviations rate $\Gamma_{x,y}$ of equation (11) in the source has an explicit form.
--
--   Let every alternative have the Bernoulli family: the member with mean parameter $\theta\in[0,1]$ is $\mathrm{Bernoulli}(\theta)=(1-\theta)\delta_0+\theta\delta_1$, with $\theta$ clamped to $[0,1]$ otherwise. Let $N_x,N_y\ge1$ be sample counts and $\theta_x,\theta_y\in(0,1)$ sample means. Write $\operatorname{logit}p=\log\frac p{1-p}$, and let
--
--   $$
--   u=\frac{1}{1+e^{-\ell}},\qquad \ell=\frac{N_x\operatorname{logit}\theta_x+N_y\operatorname{logit}\theta_y}{N_x+N_y},
--   $$
--
--   be the solution of (10). Then
--
--   $$
--   \Gamma_{x,y}=N_x\,K(u\,\|\,\theta_x)+N_y\,K(u\,\|\,\theta_y),
--   \qquad K(u\,\|\,\theta)=u\log\frac u\theta+(1-u)\log\frac{1-u}{1-\theta},
--   $$
--
--   where $K$ is the binary relative entropy, which is the Bernoulli rate function $I(u;\theta)$.
--
--   The source works out the normal case explicitly, where $\Gamma_{x,y}=(\mu_x-\mu_y)^2/\big(2(\lambda_x^2/N_x+\lambda_y^2/N_y)\big)$ (p. 3372). This theorem is the analogous closed form for the Bernoulli family that the source names in its discussion of Assumption 3 (p. 3374). The quantity $\Gamma_{x,y}$ is exactly the score compared in step (13) of the BOLD algorithm.
--
--   **Formalization Note** The member is `ENNReal.ofReal (1 - c) • dirac 0 + ENNReal.ofReal c • dirac 1` with `c = max 0 (min 1 θ)`. `gammaRate` takes values in $[0,\infty]$, and the right side is embedded with `ENNReal.ofReal`.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §3, equations (9)-(11), p. 3371; normal analogue (7)-(8), p. 3372; Bernoulli remark p. 3374.

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace BOLDSelect.Balance

theorem gammaRate_bernoulli {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (N : Fin M → ℕ) (θ : Fin M → ℝ) (x y : Fin M) (hx : 0 < N x) (hy : 0 < N y)
    (hθx : 0 < θ x ∧ θ x < 1) (hθy : 0 < θ y ∧ θ y < 1) :
    let u := 1 / (1 + Real.exp (-(((N x : ℝ) *
      (Real.log (θ x) - Real.log (1 - θ x)) + (N y : ℝ) * (Real.log (θ y) - Real.log (1 - θ y))) /
      ((N x : ℝ) + (N y : ℝ)))))
    gammaRate Fam N θ x y = ENNReal.ofReal
      ((N x : ℝ) * (u * Real.log (u / θ x) + (1 - u) * Real.log ((1 - u) / (1 - θ x))) +
       (N y : ℝ) * (u * Real.log (u / θ y) + (1 - u) * Real.log ((1 - u) / (1 - θ y)))) := by sorry

end BOLDSelect.Balance
