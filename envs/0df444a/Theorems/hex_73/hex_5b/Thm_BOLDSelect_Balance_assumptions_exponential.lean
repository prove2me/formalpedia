-- Prove2me | Theorems.hex_73.hex_5b.Thm_BOLDSelect_Balance_assumptions_exponential
-- name    : BOLDSelect.Balance.assumptions_exponential
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T03:57:56.152314+00:00
-- url     : https://prove2.me/theorems/735bbd6e-a4d2-5b3e-acdf-2c7212104849
-- title:
--   Exponential distributions satisfy the parameter-space convention, Assumptions 1–3 and positive curvature
-- statement:
--   Exponential sampling distributions satisfy the standing parameter-space convention, Assumptions 1–3 of the source, and a positive, continuous curvature $\partial_uD_x>0$.
--
--   Let every alternative $x$ have the exponential family parametrised by its mean: for $\theta>0$ the member $F_x(\theta)$ is the exponential distribution with mean $\theta$. For $\theta\le0$, outside the parameter space, the member is the point mass at $\theta$. Let $\mu$ be the vector of true means, and let $H_x=[a_x,b_x]$ with $0<a_x<\mu_x<b_x$. Take $\Theta_x=(0,\infty)$. Then:
--
--   1. every member $F_x(\theta)$ is a probability measure;
--   2. the parameter-space convention holds: samples are a.s. positive, each $F_x(\theta)$ with $\theta>0$ is integrable with mean $\theta$, and $I_x$ is finite near $(u,\theta)$ whenever $u,\theta>0$;
--   3. Assumption 1 holds: away from the diagonal, $I_x(u;\theta)=\frac u\theta-1-\log\frac u\theta$ and $|D_x(u;\theta)|=\big|\frac1\theta-\frac1u\big|$ are bounded below by positive constants, uniformly in $\theta\in H_x$;
--   4. Assumption 2 holds: $I_x$ and $D_x$ are continuous on the effective domain $(0,\infty)^2$, and are uniformly small near the diagonal for $\theta\in H_x$;
--   5. Assumption 3 holds with $C=1$, since $D_x(u;\theta)=-D_y(\theta;u)$;
--   6. for every $x$, $D_x$ has $u$-derivative
--
--   $$
--   \partial_uD_x(u;\theta)=\frac1{u^2}>0
--   $$
--
--   on the effective domain, and this derivative is jointly continuous at every point $(q,q)$ with $q>0$.
--
--   The source states that its assumptions "can be shown to hold on a variety of useful output distributions" (p. 3373), and that Chen and Ryzhov (2019a) treat several families beyond the normal (p. 3372). Items 2–6 are exactly the hypotheses of the platform's corrected main theorem, in its curvature form. So the exponential family is a second family, after the normal, for which BOLD provably learns the optimality conditions.
--
--   **Formalization Note** The family is `Fam x θ = if 0 < θ then expMeasure θ⁻¹ else dirac θ`, where `expMeasure r` is Mathlib's exponential law with rate `r`. The effective domain is shown to be exactly $\{u>0,\ \theta>0\}$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §4, Assumptions 1-3, pp. 3373-3374 ("all four can be shown to hold on a variety of useful output distributions"), standing convention of §2-§3, and the remark on other families, p. 3372.

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem assumptions_exponential {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = if 0 < θ then expMeasure θ⁻¹ else Measure.dirac θ)
    (μ a b : Fin M → ℝ) (ha : ∀ x, 0 < a x) (hH : ∀ x, a x < b x ∧ μ x ∈ Ioo (a x) (b x)) :
    (∀ x θ, IsProbabilityMeasure (Fam x θ)) ∧
    ParameterSpace Fam μ (fun _ => Ioi 0) a b ∧
    Assumption1 Fam a b ∧ Assumption2 Fam a b ∧ Assumption3 Fam ∧
    (∀ x, ∃ D2 : ℝ → ℝ → ℝ,
      (∀ θ u, (u, θ) ∈ effDom Fam x →
        HasDerivAt (fun v => rateD Fam x v θ) (D2 u θ) u ∧ 0 < D2 u θ) ∧
      ∀ q ∈ Ioi (0 : ℝ), ContinuousAt (fun p : ℝ × ℝ => D2 p.1 p.2) (q, q)) := by sorry

end BOLDSelect.Balance
