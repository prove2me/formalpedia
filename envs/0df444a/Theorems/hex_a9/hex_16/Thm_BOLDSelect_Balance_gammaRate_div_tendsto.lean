-- Prove2me | Theorems.hex_a9.hex_16.Thm_BOLDSelect_Balance_gammaRate_div_tendsto
-- name    : BOLDSelect.Balance.gammaRate_div_tendsto
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:52:53.202431+00:00
-- url     : https://prove2.me/theorems/a9167939-5811-5b72-b368-cac1ab9b1955
-- title:
--   Rescaled statistic (11) converges to the pairwise rate (4) of the limit allocation
-- statement:
--   Consistency of BOLD's rescaled rate statistic: along any path on which the empirical allocation and the sample means converge, $\Gamma^n_{x^*,x}/n$ converges to the pairwise rate (4) of the limiting allocation.
--
--   Let the sampling families satisfy the standing parameter-space convention and Assumptions 1–2, with a unique best alternative $x^*$. Suppose also that each derivative $u\mapsto D_z(u;q)$ is strictly increasing on the effective domain, for every $q\in\Theta_z$. Let $N^n$ be sample sizes and $\theta^n$ sample means with
--
--   $$
--   \frac{N^n_z}{n}\to\alpha_z>0,\qquad \theta^n_z\to\mu_z\qquad\text{for every }z .
--   $$
--
--   Then for every $x\ne x^*$,
--
--   $$
--   \frac{1}{n}\,\Gamma^n_{x^*,x}\;\longrightarrow\;\Gamma_x(\alpha)=\inf_{v\in[\mu_x,\mu_{x^*}]}\big(\alpha_{x^*}I_{x^*}(v;\mu_{x^*})+\alpha_xI_x(v;\mu_x)\big),
--   $$
--
--   where $\Gamma^n_{x^*,x}=N^n_{x^*}I_{x^*}(u^n_{x^*,x};\theta^n_{x^*})+N^n_xI_x(u^n_{x^*,x};\theta^n_x)$ is the statistic (11), computed at the solution $u^n_{x^*,x}$ of (10).
--
--   This is the asymptotic content of the source's description of (11) as "a kind of rescaled, approximate rate function … with the specific case $\Gamma^n_{x^*,x}$ being analogous to $\Gamma_x$" (p. 3372). Along the way, the roots $u^n_{x^*,x}$ of (10) converge to the unique solution of (9).
--
--   **Formalization Note** The statistic is `gammaRate`, and the division by $n$ is in $[0,\infty]$. The monotonicity hypothesis is the condition `hS` of the corrected main theorem.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §3, equations (10)-(11), p. 3372 ('a kind of rescaled, approximate rate function ... Gamma^n_{x*,x} being analogous to Gamma_x'); pairwise rate (4), p. 3370; equation (9), p. 3371.

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory ProbabilityTheory Set Finset Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem gammaRate_div_tendsto {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (μ : Fin M → ℝ)
    (Θ : Fin M → Set ℝ) (a b : Fin M → ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA1 : Assumption1 Fam a b) (hA2 : Assumption2 Fam a b)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (hH : ∀ x, a x < b x ∧ μ x ∈ Set.Ioo (a x) (b x))
    (hS : ∀ z, ∀ q ∈ Θ z, ∀ u v, (u, q) ∈ effDom Fam z → (v, q) ∈ effDom Fam z → u < v →
      rateD Fam z u q < rateD Fam z v q)
    (N : ℕ → Fin M → ℕ) (θ : ℕ → Fin M → ℝ) (α : Fin M → ℝ) (hα : ∀ x, 0 < α x)
    (hN : ∀ x, Tendsto (fun n => (N n x : ℝ) / n) atTop (𝓝 (α x)))
    (hθ : ∀ x, Tendsto (fun n => θ n x) atTop (𝓝 (μ x))) (x : Fin M) (hx : x ≠ xstar) :
    Tendsto (fun n => gammaRate Fam (N n) (θ n) xstar x / n) atTop
      (𝓝 (⨅ v ∈ Icc (μ x) (μ xstar), ENNReal.ofReal (α xstar) * rateE Fam xstar v (μ xstar) +
        ENNReal.ofReal (α x) * rateE Fam x v (μ x))) := by sorry

end BOLDSelect.Balance
