-- Prove2me | Theorems.hex_d3.hex_41.Thm_BOLDSelect_Balance_gammaRate_div_tendsto_poisson
-- name    : BOLDSelect.Balance.gammaRate_div_tendsto_poisson
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T18:38:53.787489+00:00
-- url     : https://prove2.me/theorems/d34168f5-6c1c-5804-b8d5-bc356dfcea9c
-- title:
--   Poisson: $\Gamma^n_{x^*,x}/n$ converges to the pairwise rate (4) of the limiting allocation
-- statement:
--   For Poisson outputs, BOLD's rescaled rate statistic is consistent: along any path on which the empirical allocation and the sample means converge, $\Gamma^n_{x^*,x}/n$ converges to the pairwise rate (4) of the limiting allocation.
--
--   Let every alternative have Poisson outputs, so that $I(u;\theta)=u\log(u/\theta)-u+\theta$ for $u,\theta>0$. Fix two alternatives $x^*$ and $x$ with true means $0<\mu_x<\mu_{x^*}$. Let $N^n$ be sample sizes and $\theta^n$ sample means with
--
--   $$
--   \frac{N^n_{x^*}}{n}\to\alpha_{x^*}>0,\qquad \frac{N^n_x}{n}\to\alpha_x>0,\qquad \theta^n_{x^*}\to\mu_{x^*},\qquad \theta^n_x\to\mu_x .
--   $$
--
--   Then
--
--   $$
--   \frac{1}{n}\,\Gamma^n_{x^*,x}\;\longrightarrow\;\Gamma_x(\alpha)=\inf_{v\in[\mu_x,\mu_{x^*}]}\big(\alpha_{x^*}I_{x^*}(v;\mu_{x^*})+\alpha_xI_x(v;\mu_x)\big),
--   $$
--
--   where $\Gamma^n_{x^*,x}=N^n_{x^*}I_{x^*}(u^n;\theta^n_{x^*})+N^n_xI_x(u^n;\theta^n_x)$ is the statistic (11), computed at the solution $u^n$ of (10).
--
--   This makes precise the paper's description of (11) as "a kind of rescaled, approximate rate function … with the specific case $\Gamma^n_{x^*,x}$ being analogous to $\Gamma_x$" (p. 3372). It is the Poisson case of the platform's general result `gammaRate_div_tendsto`, which needs a parameter-space hypothesis that Poisson outputs do not satisfy.
--
--   **Formalization Note** The statistic is `gammaRate`, and the division by $n$ is in $[0,\infty]$. The family is $\theta\mapsto\mathrm{Poisson}(\theta)$, pushed forward to $\mathbb R$. Only the two alternatives involved need converging allocations and means.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 3, p. 3372, eqs. (10)-(11) ('a kind of rescaled, approximate rate function ... Gamma^n_{x*,x} being analogous to Gamma_x'); Section 2, p. 3370, eq. (4); Poisson family

import Theorems.hex_8d.hex_31.Thm_BOLDSelect_Balance_rateI_poisson
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem gammaRate_div_tendsto_poisson {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (N : ℕ → Fin M → ℕ) (θ : ℕ → Fin M → ℝ) (xstar x : Fin M) (μs μx αs αx : ℝ)
    (hμx : 0 < μx) (hlt : μx < μs) (hαs : 0 < αs) (hαx : 0 < αx)
    (hNs : Tendsto (fun n => (N n xstar : ℝ) / n) atTop (𝓝 αs))
    (hNx : Tendsto (fun n => (N n x : ℝ) / n) atTop (𝓝 αx))
    (hθs : Tendsto (fun n => θ n xstar) atTop (𝓝 μs))
    (hθx : Tendsto (fun n => θ n x) atTop (𝓝 μx)) :
    Tendsto (fun n => gammaRate Fam (N n) (θ n) xstar x / n) atTop
      (𝓝 (⨅ v ∈ Icc μx μs, ENNReal.ofReal αs * rateE Fam xstar v μs +
        ENNReal.ofReal αx * rateE Fam x v μx)) := by sorry

end BOLDSelect.Balance
