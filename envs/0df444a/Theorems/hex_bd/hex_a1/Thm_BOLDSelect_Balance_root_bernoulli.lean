-- Prove2me | Theorems.hex_bd.hex_a1.Thm_BOLDSelect_Balance_root_bernoulli
-- name    : BOLDSelect.Balance.root_bernoulli
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T03:16:44.05438+00:00
-- url     : https://prove2.me/theorems/bda19f6f-304b-5be5-b877-0a51ae36e267
-- title:
--   Bernoulli case of (10): the logit of the root is the weighted average logit
-- statement:
--   For Bernoulli sampling distributions, the solution of equation (10) of the source is unique and explicit: its logit is the count-weighted average of the logits of the two sample means.
--
--   Let every alternative have the Bernoulli family: the member with mean parameter $\theta\in[0,1]$ is $\mathrm{Bernoulli}(\theta)=(1-\theta)\delta_0+\theta\delta_1$, with $\theta$ clamped to $[0,1]$ otherwise. Let $N_x,N_y\ge1$ be sample counts and $\theta_x,\theta_y\in(0,1)$ sample means. Write $\operatorname{logit}p=\log\frac{p}{1-p}$ and $\sigma(t)=\frac1{1+e^{-t}}$ for its inverse. Then equation (10),
--
--   $$
--   N_x D_x(u;\theta_x)+N_y D_y(u;\theta_y)=0,
--   $$
--
--   has exactly one solution $u$ between $\theta_x$ and $\theta_y$, namely
--
--   $$
--   u_{x,y}=\sigma\!\left(\frac{N_x\operatorname{logit}\theta_x+N_y\operatorname{logit}\theta_y}{N_x+N_y}\right).
--   $$
--
--   Consequently the platform's `root` (the solution of (10) chosen by BOLD) equals this value.
--
--   The source asserts that (10) has a unique solution (p. 3371) and works out the normal case explicitly (p. 3372, where $u_{x,y}$ is a precision-weighted average of the sample means). This theorem is the analogous closed form for the Bernoulli family that the source names in its discussion of Assumption 3 (p. 3374). Here the averaging happens on the logit scale.
--
--   **Formalization Note** The member is `ENNReal.ofReal (1 - c) • dirac 0 + ENNReal.ofReal c • dirac 1` with `c = max 0 (min 1 θ)`; $\operatorname{logit}\theta$ is written `Real.log θ - Real.log (1 - θ)` and $\sigma(t)$ as `1 / (1 + Real.exp (-t))`.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §3, equations (9)-(10), p. 3371 (uniqueness of the solution of (10)); normal analogue p. 3372; Bernoulli remark p. 3374.

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace BOLDSelect.Balance

theorem root_bernoulli {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (N : Fin M → ℕ) (θ : Fin M → ℝ) (x y : Fin M) (hx : 0 < N x) (hy : 0 < N y)
    (hθx : 0 < θ x ∧ θ x < 1) (hθy : 0 < θ y ∧ θ y < 1) :
    root Fam N θ x y = 1 / (1 + Real.exp (-(((N x : ℝ) *
      (Real.log (θ x) - Real.log (1 - θ x)) + (N y : ℝ) * (Real.log (θ y) - Real.log (1 - θ y))) /
      ((N x : ℝ) + (N y : ℝ))))) := by sorry

end BOLDSelect.Balance
