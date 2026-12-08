-- Prove2me | Theorems.hex_a5.hex_47.Thm_BOLDSelect_Balance_gammaRate_div_tendsto_bernoulli
-- name    : BOLDSelect.Balance.gammaRate_div_tendsto_bernoulli
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T18:40:12.595365+00:00
-- url     : https://prove2.me/theorems/a5472599-f481-5ca8-9e67-9bf3b2201aed
-- title:
--   Bernoulli: $\Gamma^n_{x^*,x}/n$ converges to the pairwise rate (4) of the limiting allocation
-- statement:
--   For Bernoulli outputs, BOLD's rescaled rate statistic is consistent: along any path on which the empirical allocation and the sample means converge, $\Gamma^n_{x^*,x}/n$ converges to the pairwise rate (4) of the limiting allocation.
--
--   Let every alternative have Bernoulli outputs, so that $I(u;\theta)=K(u,\theta)=u\log\frac u\theta+(1-u)\log\frac{1-u}{1-\theta}$ is the Bernoulli Kullback–Leibler divergence. Fix two alternatives $x^*$ and $x$ with success probabilities $0<\mu_x<\mu_{x^*}<1$. Let $N^n$ be sample sizes and $\theta^n$ sample means with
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
--   This makes precise the paper's description of (11) as "a kind of rescaled, approximate rate function … with the specific case $\Gamma^n_{x^*,x}$ being analogous to $\Gamma_x$" (p. 3372). It is the Bernoulli case of the platform's general result `gammaRate_div_tendsto`, which needs a parameter-space hypothesis that Bernoulli outputs do not satisfy.
--
--   **Formalization Note** The statistic is `gammaRate`, and the division by $n$ is in $[0,\infty]$. The family is the two-point law $(1-\theta)\delta_0+\theta\delta_1$, with $\theta$ clamped to $[0,1]$. Only the two alternatives involved need converging allocations and means.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 3, p. 3372, eqs. (10)-(11) ('a kind of rescaled, approximate rate function ... Gamma^n_{x*,x} being analogous to Gamma_x'); Section 2, p. 3370, eq. (4); Bernoulli family

import Theorems.hex_82.hex_af.Thm_BOLDSelect_Balance_rateI_bernoulli
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem gammaRate_div_tendsto_bernoulli {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (N : ℕ → Fin M → ℕ) (θ : ℕ → Fin M → ℝ) (xstar x : Fin M) (μs μx αs αx : ℝ)
    (hμx : 0 < μx) (hlt : μx < μs) (hμs : μs < 1) (hαs : 0 < αs) (hαx : 0 < αx)
    (hNs : Tendsto (fun n => (N n xstar : ℝ) / n) atTop (𝓝 αs))
    (hNx : Tendsto (fun n => (N n x : ℝ) / n) atTop (𝓝 αx))
    (hθs : Tendsto (fun n => θ n xstar) atTop (𝓝 μs))
    (hθx : Tendsto (fun n => θ n x) atTop (𝓝 μx)) :
    Tendsto (fun n => gammaRate Fam (N n) (θ n) xstar x / n) atTop
      (𝓝 (⨅ v ∈ Icc μx μs, ENNReal.ofReal αs * rateE Fam xstar v μs +
        ENNReal.ofReal αx * rateE Fam x v μx)) := by sorry

end BOLDSelect.Balance
