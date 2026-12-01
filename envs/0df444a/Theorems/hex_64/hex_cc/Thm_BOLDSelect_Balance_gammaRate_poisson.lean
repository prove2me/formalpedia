-- Prove2me | Theorems.hex_64.hex_cc.Thm_BOLDSelect_Balance_gammaRate_poisson
-- name    : BOLDSelect.Balance.gammaRate_poisson
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T04:45:30.297819+00:00
-- url     : https://prove2.me/theorems/64cc11c3-38bb-55b1-99ca-81ca1802fe81
-- title:
--   Closed form of the root of (10) and of $\Gamma_{x,y}$ for Poisson distributions
-- statement:
--   Explicit form of the solution of (10) and of the rescaled rate $\Gamma^n_{x,y}$ of (11) for Poisson sampling distributions.
--
--   For $\theta>0$ let $F_z(\theta)$ be the Poisson law with mean $\theta$, so that $I_z(u;\theta)=u\log\frac u\theta-u+\theta$ and $D_z(u;\theta)=\log\frac u\theta$ for $u>0$. Let $x,y$ be alternatives with plug-in means $\theta_x,\theta_y>0$ and sample sizes $N_x,N_y$, not both zero. Then the solution $u_{x,y}$ of (10) is the weighted geometric mean
--
--   $$
--   u_{x,y}=\theta_x^{\,N_x/(N_x+N_y)}\,\theta_y^{\,N_y/(N_x+N_y)}=\exp\Big(\frac{N_x\log\theta_x+N_y\log\theta_y}{N_x+N_y}\Big),
--   $$
--
--   and
--
--   $$
--   \Gamma_{x,y}=N_x\theta_x+N_y\theta_y-(N_x+N_y)\,u_{x,y}.
--   $$
--
--   The source notes that for a family other than the normal "one should derive $I_x$ in that setting and obtain an explicit form for (12)–(13); this form will be different from (14)–(15), but will likewise be straightforward to compute" (p. 3372). This theorem gives that explicit form for Poisson families. In particular, $\Gamma_{x,y}$ is the gap between the arithmetic and the geometric weighted means of $\theta_x$ and $\theta_y$, multiplied by $N_x+N_y$.
--
--   **Formalization Note** The family is `Fam x θ = if 0 < θ then (poissonMeasure θ.toNNReal).map Nat.cast else dirac θ`. `root` is the platform's choice of a solution of (10) on the segment, and the theorem also shows it equals the weighted geometric mean.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §3, equations (10)-(11) and the remark on explicit forms of (12)-(13) for other families, p. 3372.

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem gammaRate_poisson {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (N : Fin M → ℕ) (θ : Fin M → ℝ) (x y : Fin M) (hθx : 0 < θ x) (hθy : 0 < θ y)
    (hN : 0 < N x + N y) (u : ℝ)
    (hu : u = Real.exp (((N x : ℝ) * Real.log (θ x) + (N y : ℝ) * Real.log (θ y)) /
      ((N x : ℝ) + (N y : ℝ)))) :
    root Fam N θ x y = u ∧
      gammaRate Fam N θ x y =
        ENNReal.ofReal ((N x : ℝ) * θ x + (N y : ℝ) * θ y - ((N x : ℝ) + (N y : ℝ)) * u) := by sorry

end BOLDSelect.Balance
