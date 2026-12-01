-- Prove2me | Theorems.hex_b5.hex_e2.Thm_BOLDSelect_Balance_balanceSum_poisson
-- name    : BOLDSelect.Balance.balanceSum_poisson
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T04:52:11.122712+00:00
-- url     : https://prove2.me/theorems/b5e23610-6186-5f4d-aa79-88d8d3acc36e
-- title:
--   Explicit total balance test (12) for Poisson distributions
-- statement:
--   Explicit form of the total balance test (12) of BOLD for Poisson sampling distributions.
--
--   For $\theta>0$ let $F_z(\theta)$ be the Poisson law with mean $\theta$, so that $I_z(u;\theta)=u\log\frac u\theta-u+\theta$ for $u>0$. Let all plug-in means $\theta_z$ be positive. Fix a designated alternative $b$, and suppose $N_b+N_x>0$ for every $x\ne b$. For $x\ne b$ let
--
--   $$
--   U_x=\exp\Big(\frac{N_b\log\theta_b+N_x\log\theta_x}{N_b+N_x}\Big)
--   $$
--
--   be the weighted geometric mean of $\theta_b$ and $\theta_x$; it is the solution $u_{b,x}$ of (10). Then the left side of (12) is
--
--   $$
--   \sum_{x\ne b}\frac{I_b(u_{b,x};\theta_b)}{I_x(u_{b,x};\theta_x)}
--   =\sum_{x\ne b}\frac{U_x\log(U_x/\theta_b)-U_x+\theta_b}{U_x\log(U_x/\theta_x)-U_x+\theta_x} .
--   $$
--
--   The source states that for a non-normal family "one should derive $I_x$ in that setting and obtain an explicit form for (12)–(13)" (p. 3372). Together with the closed form of $\Gamma_{x,y}$ for Poisson families, this gives both BOLD decision quantities in closed form.
--
--   **Formalization Note** The sum is `balanceSum`, with ratios computed in $[0,\infty]$ as on the platform; the family is `Fam x θ = if 0 < θ then (poissonMeasure θ.toNNReal).map Nat.cast else dirac θ`.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §3, equations (10) and (12), Figure 1, and the remark on explicit forms of (12)-(13) for other families, p. 3372.

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem balanceSum_poisson {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (N : Fin M → ℕ) (θ : Fin M → ℝ) (hθ : ∀ x, 0 < θ x) (b : Fin M)
    (hN : ∀ x, x ≠ b → 0 < N b + N x) (U : Fin M → ℝ)
    (hU : ∀ x, U x = Real.exp (((N b : ℝ) * Real.log (θ b) + (N x : ℝ) * Real.log (θ x)) /
      ((N b : ℝ) + (N x : ℝ)))) :
    balanceSum Fam N θ b = ∑ x ∈ univ.erase b,
      ENNReal.ofReal (U x * Real.log (U x / θ b) - U x + θ b) /
        ENNReal.ofReal (U x * Real.log (U x / θ x) - U x + θ x) := by sorry

end BOLDSelect.Balance
