-- Prove2me | Theorems.hex_bb.hex_ff.Thm_BOLDSelect_Balance_balanceSum_bernoulli
-- name    : BOLDSelect.Balance.balanceSum_bernoulli
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T04:55:13.380275+00:00
-- url     : https://prove2.me/theorems/bbff6b0b-e305-51c9-9c2e-0730a635b25b
-- title:
--   Explicit total balance test (12) for Bernoulli distributions
-- statement:
--   Explicit form of the total balance test (12) of BOLD for Bernoulli sampling distributions.
--
--   Let every alternative have the Bernoulli family: the member with mean parameter $\theta\in[0,1]$ is $(1-\theta)\delta_0+\theta\delta_1$, with $\theta$ clamped to $[0,1]$ otherwise. Let all sample counts be positive and all sample means $\theta_z\in(0,1)$. Fix a designated alternative $b$. Write $\operatorname{logit}p=\log\frac p{1-p}$, and for $x\ne b$ let
--
--   $$
--   U_x=\frac1{1+\exp\!\Big(-\dfrac{N_b\operatorname{logit}\theta_b+N_x\operatorname{logit}\theta_x}{N_b+N_x}\Big)}
--   $$
--
--   be the solution $u_{b,x}$ of (10). Write $K(u\|\theta)=u\log\frac u\theta+(1-u)\log\frac{1-u}{1-\theta}$ for the Bernoulli rate function, which is the Kullback–Leibler divergence. Then the left side of (12) is
--
--   $$
--   \sum_{x\ne b}\frac{I_b(u_{b,x};\theta_b)}{I_x(u_{b,x};\theta_x)}=\sum_{x\ne b}\frac{K(U_x\|\theta_b)}{K(U_x\|\theta_x)} .
--   $$
--
--   The source mentions Bernoulli sampling as the motivating discrete example (pp. 3372, 3374), and states that for a non-normal family "one should derive $I_x$ in that setting and obtain an explicit form for (12)–(13)" (p. 3372). Together with the closed form of $\Gamma_{x,y}$ for Bernoulli families, this gives both BOLD decision quantities in closed form.
--
--   **Formalization Note** The sum is `balanceSum`, with ratios computed in $[0,\infty]$ as on the platform.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §3, equations (10) and (12), Figure 1, Step 1 remark on Bernoulli, and the remark on explicit forms of (12)-(13) for other families, p. 3372.

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace BOLDSelect.Balance

theorem balanceSum_bernoulli {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (N : Fin M → ℕ) (hN : ∀ x, 0 < N x) (θ : Fin M → ℝ) (hθ : ∀ x, 0 < θ x ∧ θ x < 1)
    (b : Fin M) (U : Fin M → ℝ)
    (hU : ∀ x, U x = 1 / (1 + Real.exp (-(((N b : ℝ) *
      (Real.log (θ b) - Real.log (1 - θ b)) + (N x : ℝ) * (Real.log (θ x) - Real.log (1 - θ x))) /
      ((N b : ℝ) + (N x : ℝ)))))) :
    balanceSum Fam N θ b = ∑ x ∈ Finset.univ.erase b,
      ENNReal.ofReal (U x * Real.log (U x / θ b) + (1 - U x) * Real.log ((1 - U x) / (1 - θ b))) /
        ENNReal.ofReal (U x * Real.log (U x / θ x) + (1 - U x) * Real.log ((1 - U x) / (1 - θ x))) := by sorry

end BOLDSelect.Balance
