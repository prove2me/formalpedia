-- Prove2me | Theorems.hex_68.hex_a2.Thm_BOLDSelect_Balance_gammaRate_tendsto_top_gamma
-- name    : BOLDSelect.Balance.gammaRate_tendsto_top_gamma
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T18:00:40.27859+00:00
-- url     : https://prove2.me/theorems/68a256c6-af0a-5d1d-8f8c-2e8db229a1f3
-- title:
--   Gamma: the BOLD rate (11) tends to infinity
-- statement:
--   For gamma outputs with known shapes, the BOLD rate (11) grows without bound once two alternatives are sampled infinitely often and their sample means settle at different values.
--
--   Let every alternative $z$ have gamma outputs with known shape $k_z>0$ and mean $\theta>0$ (rate $k_z/\theta$). Consider two alternatives $x,y$ along a sequence of times $n$, with sample counts $N^n_x,N^n_y$ and sample means $\theta^n_x,\theta^n_y$, and with the BOLD root $u^n_{x,y}$ of (10). Suppose:
--
--   1. $N^n_x\to\infty$ and $N^n_y\to\infty$;
--   2. $\theta^n_x\to\mu_x$ and $\theta^n_y\to\mu_y$, where $\mu_x,\mu_y>0$ and $\mu_x\ne\mu_y$.
--
--   Then
--   $$\Gamma^n_{x,y}=N^n_xI_x(u^n_{x,y};\theta^n_x)+N^n_yI_y(u^n_{x,y};\theta^n_y)\longrightarrow\infty .$$
--
--   This makes precise, for gamma outputs, the intuition on p. 3372 that "(11) suggests that $\Gamma^n_{x^*,x}$ will also increase to infinity". That growth is what the selection rule (13) balances across suboptimal alternatives.
--
--   **Formalization Note** $\Gamma^n_{x,y}$ is `gammaRate Fam (N n) (θ n) x y` in $[0,\infty]$, and convergence is to $\top$. The family is $\theta\mapsto$ `gammaMeasure (k z) (k z / θ)` for $\theta>0$ and the Dirac mass at $\theta$ otherwise.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 3, p. 3372: (11) Gamma^n_(x,y) = N^n_x I^n_x(u^n_(x,y)) + N^n_y I^n_y(u^n_(x,y)) and the remark that Gamma^n_(x*,x) increases to infinity when all N^n_x -> infinity; Section 4, p. 3373 (Assumption 1); gamma family with known shapes

import Theorems.hex_80.hex_12.Thm_BOLDSelect_Balance_gammaRate_tendsto_top
import Theorems.hex_ad.hex_d0.Thm_BOLDSelect_Balance_assumptions_gamma

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem gammaRate_tendsto_top_gamma {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (k : Fin M → ℝ)
    (hk : ∀ x, 0 < k x)
    (hFam : ∀ x θ, Fam x θ = if 0 < θ then gammaMeasure (k x) (k x / θ) else Measure.dirac θ)
    (N : ℕ → Fin M → ℕ) (θ : ℕ → Fin M → ℝ) (x y : Fin M) (μx μy : ℝ) (hne : μx ≠ μy)
    (hμx : 0 < μx) (hμy : 0 < μy)
    (hNx : Tendsto (fun n => N n x) atTop atTop) (hNy : Tendsto (fun n => N n y) atTop atTop)
    (hθx : Tendsto (fun n => θ n x) atTop (𝓝 μx)) (hθy : Tendsto (fun n => θ n y) atTop (𝓝 μy)) :
    Tendsto (fun n => gammaRate Fam (N n) (θ n) x y) atTop (𝓝 ⊤) := by sorry

end BOLDSelect.Balance
