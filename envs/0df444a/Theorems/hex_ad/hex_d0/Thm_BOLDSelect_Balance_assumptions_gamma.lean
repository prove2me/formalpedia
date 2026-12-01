-- Prove2me | Theorems.hex_ad.hex_d0.Thm_BOLDSelect_Balance_assumptions_gamma
-- name    : BOLDSelect.Balance.assumptions_gamma
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T04:21:58.496204+00:00
-- url     : https://prove2.me/theorems/add0f804-6c97-5332-8096-4a6b7e5e14f5
-- title:
--   Gamma families satisfy the parameter-space convention, Assumptions 1–3, and the curvature condition
-- statement:
--   Gamma sampling distributions with known shapes satisfy the standing parameter-space convention, Assumptions 1–3 of the source, and a positive, continuous curvature condition on the rate derivative.
--
--   Fix shapes $k_x>0$ and parametrise each alternative's family by its mean: for $\theta>0$, $F_x(\theta)$ is the gamma law with shape $k_x$ and rate $k_x/\theta$. For $\theta\le0$ it is the point mass at $\theta$. Let $\mu_x$ be the true means and let $0<a_x<\mu_x<b_x$ define the intervals $H_x=[a_x,b_x]$. Then:
--
--   1. every $F_x(\theta)$ is a probability measure;
--   2. with $\Theta_x=(0,\infty)$ the parameter-space convention holds: $\Theta_x$ is an open interval containing $H_x$ and carrying $F_x(\mu_x)$; every $F_x(\theta)$, $\theta\in\Theta_x$, is integrable with mean $\theta$; and $(u,\theta)$ lies in the effective domain whenever $u$ is between two parameters;
--   3. Assumptions 1, 2 and 3 of the source hold, the last with constant $C=k_x/k_y$;
--   4. $D_x(u;\theta)=k_x(1/\theta-1/u)$ has $u$-derivative $k_x/u^2>0$ on the effective domain $\{u>0,\theta>0\}$, continuous at the diagonal.
--
--   The source says its assumptions "can be shown to hold on a variety of useful output distributions" (p. 3373) and that $I_x$ must be derived for each family (p. 3372). This theorem verifies them for gamma families, which include the exponential family ($k_x=1$). Combined with the platform's corrected main theorem, which replaces Assumption 4 by the curvature condition in item 4, it yields the asymptotic optimality of BOLD for gamma sampling.
--
--   **Formalization Note** The family is `Fam x θ = if 0 < θ then gammaMeasure (k x) (k x / θ) else dirac θ`, using Mathlib's `gammaMeasure` (shape, rate).
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §4, Assumptions 1-3, pp. 3373-3374 ('all four can be shown to hold on a variety of useful output distributions'); remark on other families, p. 3372.

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem assumptions_gamma {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (k : Fin M → ℝ)
    (hk : ∀ x, 0 < k x)
    (hFam : ∀ x θ, Fam x θ = if 0 < θ then gammaMeasure (k x) (k x / θ) else Measure.dirac θ)
    (μ a b : Fin M → ℝ) (ha : ∀ x, 0 < a x) (hH : ∀ x, a x < b x ∧ μ x ∈ Ioo (a x) (b x)) :
    (∀ x θ, IsProbabilityMeasure (Fam x θ)) ∧
    ParameterSpace Fam μ (fun _ => Ioi 0) a b ∧
    Assumption1 Fam a b ∧ Assumption2 Fam a b ∧ Assumption3 Fam ∧
    (∀ x, ∃ D2 : ℝ → ℝ → ℝ,
      (∀ θ u, (u, θ) ∈ effDom Fam x →
        HasDerivAt (fun v => rateD Fam x v θ) (D2 u θ) u ∧ 0 < D2 u θ) ∧
      ∀ q ∈ Ioi (0 : ℝ), ContinuousAt (fun p : ℝ × ℝ => D2 p.1 p.2) (q, q)) := by sorry

end BOLDSelect.Balance
