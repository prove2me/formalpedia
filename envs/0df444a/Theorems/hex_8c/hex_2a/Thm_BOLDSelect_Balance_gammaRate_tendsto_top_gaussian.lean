-- Prove2me | Theorems.hex_8c.hex_2a.Thm_BOLDSelect_Balance_gammaRate_tendsto_top_gaussian
-- name    : BOLDSelect.Balance.gammaRate_tendsto_top_gaussian
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T18:00:46.741501+00:00
-- url     : https://prove2.me/theorems/8c2ad238-57be-59b0-b017-64ed7d0ab2a7
-- title:
--   Normal: the BOLD rate (11) tends to infinity
-- statement:
--   For normal outputs with known variances, the BOLD rate (11) grows without bound once two alternatives are sampled infinitely often and their sample means settle at different values.
--
--   Let every alternative $z$ have outputs $\mathcal N(\theta,\sigma_z^2)$ with known variance $\sigma_z^2>0$. Consider two alternatives $x,y$ along a sequence of times $n$, with sample counts $N^n_x,N^n_y$ and sample means $\theta^n_x,\theta^n_y$, and with the BOLD root $u^n_{x,y}$ of (10). Suppose:
--
--   1. $N^n_x\to\infty$ and $N^n_y\to\infty$;
--   2. $\theta^n_x\to\mu_x$ and $\theta^n_y\to\mu_y$, where $\mu_x\ne\mu_y$.
--
--   Then
--   $$\Gamma^n_{x,y}=N^n_xI_x(u^n_{x,y};\theta^n_x)+N^n_yI_y(u^n_{x,y};\theta^n_y)\longrightarrow\infty .$$
--
--   This makes precise, for normal outputs, the intuition on p. 3372 that "(11) suggests that $\Gamma^n_{x^*,x}$ will also increase to infinity". That growth is what the selection rule (13) balances across suboptimal alternatives.
--
--   **Formalization Note** $\Gamma^n_{x,y}$ is `gammaRate Fam (N n) (θ n) x y` in $[0,\infty]$, and convergence is to $\top$. The family is $\theta\mapsto$ `gaussianReal θ (s z)` with $s_z=\sigma_z^2\ne0$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 3, p. 3372: (11) Gamma^n_(x,y) = N^n_x I^n_x(u^n_(x,y)) + N^n_y I^n_y(u^n_(x,y)) and the remark that Gamma^n_(x*,x) increases to infinity when all N^n_x -> infinity; Section 4, p. 3373 (Assumption 1); normal family with known variances

import Theorems.hex_80.hex_12.Thm_BOLDSelect_Balance_gammaRate_tendsto_top
import Theorems.hex_ff.hex_91.Thm_BOLDSelect_Balance_assumptions_gaussian

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem gammaRate_tendsto_top_gaussian {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0)
    (hs : ∀ x, s x ≠ 0) (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x))
    (N : ℕ → Fin M → ℕ) (θ : ℕ → Fin M → ℝ) (x y : Fin M) (μx μy : ℝ) (hne : μx ≠ μy)
    (hNx : Tendsto (fun n => N n x) atTop atTop) (hNy : Tendsto (fun n => N n y) atTop atTop)
    (hθx : Tendsto (fun n => θ n x) atTop (𝓝 μx)) (hθy : Tendsto (fun n => θ n y) atTop (𝓝 μy)) :
    Tendsto (fun n => gammaRate Fam (N n) (θ n) x y) atTop (𝓝 ⊤) := by sorry

end BOLDSelect.Balance
