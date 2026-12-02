-- Prove2me | Theorems.hex_93.hex_b5.Thm_BOLDSelect_Balance_normal_pics_rate
-- name    : BOLDSelect.Balance.normal_pics_rate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:25:23.01178+00:00
-- url     : https://prove2.me/theorems/93b55f91-5364-5b6c-a6b2-ccc049995304
-- title:
--   Large deviations rate (1) of incorrect selection: normal case
-- statement:
--   The large deviations rate (1) of the probability of incorrect selection, in the normal case with a static allocation.
--
--   Let there be $M$ alternatives, where alternative $x$ has normal observations $N(\mu_x,\lambda_x^2)$ with $\lambda_x^2>0$, and $x^*$ is the unique best ($\mu_x<\mu_{x^*}$ for $x\ne x^*$). There is at least one other alternative. Fix a static allocation with proportions $\alpha_x>0$. After $n$ samples the estimates $\theta^n_x$, $x=1,\dots,M$, are independent with
--
--   $$
--   \theta^n_x\sim N\!\left(\mu_x,\ \frac{\lambda_x^2}{\alpha_x n}\right),
--   $$
--
--   the law of the sample mean of $\alpha_xn$ observations. Then the probability that some alternative appears better than $x^*$ satisfies
--
--   $$
--   \lim_{n\to\infty}-\frac1n\log P\big(\exists\,x\ne x^*:\ \theta^n_{x^*}<\theta^n_x\big)
--   =\min_{x\ne x^*}\frac{(\mu_{x^*}-\mu_x)^2}{2\left(\lambda_{x^*}^2/\alpha_{x^*}+\lambda_x^2/\alpha_x\right)}=\Gamma(\alpha;\mu).
--   $$
--
--   This is the result (1) of Glynn and Juneja (2004), as recalled in the source (p. 3369), in the normal case. The probability of incorrect selection vanishes exponentially, and the exponent is the slowest of the pairwise rates $\Gamma_x$ in (3). The right-hand side is the objective of the static problem (2) for normal families.
--
--   **Formalization Note** The estimates are random variables $\theta^n_x$ on a probability space, independent for each $n$, with the stated normal laws (the variance is $0$ at $n=0$, which does not affect the limit). Incorrect selection is the event that some $x\ne x^*$ strictly beats $x^*$. It differs from $\{x^{*,n}\ne x^*\}$ only by a null set of ties.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §2, eq. (1) and (3), p. 3369, in the normal case of p. 3371 (I_x(u) = (u - mu_x)^2/(2 lambda_x^2)); Glynn and Juneja 2004, Example 1.

import Mathlib

open MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem normal_pics_rate {M : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (μ : Fin M → ℝ) (lam2 α : Fin M → ℝ≥0)
    (hlam : ∀ x, lam2 x ≠ 0) (hα : ∀ x, α x ≠ 0)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar) (hne : ∃ x, x ≠ xstar)
    (θ : ℕ → Fin M → Ω → ℝ) (hmeas : ∀ n x, Measurable (θ n x))
    (hind : ∀ n, iIndepFun (θ n) P)
    (hlaw : ∀ n x, P.map (θ n x) = gaussianReal (μ x) (lam2 x / (α x * n))) :
    Tendsto (fun n : ℕ => -Real.log (P.real {ω | ∃ x, x ≠ xstar ∧ θ n xstar ω < θ n x ω}) / n)
      atTop (𝓝 (⨅ x : {x : Fin M // x ≠ xstar},
        (μ xstar - μ x) ^ 2 / (2 * ((lam2 xstar : ℝ) / α xstar + (lam2 x : ℝ) / α x)))) := by sorry

end BOLDSelect.Balance
