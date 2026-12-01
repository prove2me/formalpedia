-- Prove2me | Theorems.hex_a7.hex_b4.Thm_BOLDSelect_Balance_bold_total_balance_of_consistent_strict
-- name    : BOLDSelect.Balance.bold_total_balance_of_consistent_strict
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T00:55:05.883918+00:00
-- url     : https://prove2.me/theorems/a7b41d4a-0938-586e-a416-dd384400582f
-- title:
--   Total balance $\Delta^n\to1$ along consistent BOLD paths (strictly convex rates)
-- statement:
--   This is a pathwise (deterministic) form of Theorem 3, the total balance condition, under strict convexity of the rate functions.
--
--   Consider one sample path of BOLD with $M>2$ alternatives, true means $\mu_x$ (distinct, best alternative $x^*$, each $\mu_x$ interior to $H_x$), a parameter space $\Theta$, and Assumptions 1-3. Assume:
--
--   1. along the path, the running averages of the observations of each alternative converge to its mean $\mu_x$ (law of large numbers);
--   2. every alternative is sampled infinitely often (consistency, Theorem 1), i.e. $N^n_x\to\infty$ for every $x$;
--   3. for each $z$ and $q\in\Theta_z$, the derivative $u\mapsto D_z(u;q)$ is strictly increasing on the effective domain, i.e. the rate functions are strictly convex. This makes the solution $u^n_{x^*,x}$ of (10) unique, as asserted in the paper on p. 3371.
--
--   Then the left side of the total balance condition (12) converges to one:
--   $$
--   \Delta^n=\sum_{x\neq x^*}\frac{I_{x^*}\!\left(u^n_{x^*,x};\theta^n_{x^*}\right)}{I_x\!\left(u^n_{x^*,x};\theta^n_x\right)}\;\longrightarrow\;1\qquad(n\to\infty).
--   $$
--
--   This is the asymptotic form of the optimality condition (5). Combined with consistency and the strong law of large numbers it yields Theorem 3 almost surely whenever the rate functions are strictly convex. Without strict convexity, the formalized Theorem 3 can fail because the solution of (10) is not unique; see the mission discussion.
--
--   **Formalization Note** $\Delta^n$ is `balanceSum` evaluated at the sample counts and sample means after $n$ steps; it takes values in $[0,\infty]$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §4, Theorem 3 and the discussion of its proof, p. 3374; eq. (10)-(12), pp. 3371-3372 (uniqueness of u asserted p. 3371). Strict convexity is an added hypothesis.

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace BOLDSelect.Balance

theorem bold_total_balance_of_consistent_strict
    {M : ℕ} (hM : 2 < M)
    (Fam : Fin M → ℝ → Measure ℝ) (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ))
    (μ : Fin M → ℝ) (hμ : Function.Injective μ)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (a b : Fin M → ℝ) (hH : ∀ x, a x < b x ∧ μ x ∈ Set.Ioo (a x) (b x))
    (Θ : Fin M → Set ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA1 : Assumption1 Fam a b) (hA2 : Assumption2 Fam a b) (hA3 : Assumption3 Fam)
    (hS : ∀ z, ∀ q ∈ Θ z, ∀ u v, (u, q) ∈ effDom Fam z → (v, q) ∈ effDom Fam z → u < v →
      rateD Fam z u q < rateD Fam z v q)
    (w : Fin M → ℕ → ℝ) (hwΘ : ∀ x k, w x k ∈ Θ x)
    (hLLN : ∀ x, Tendsto (fun k : ℕ => (∑ j ∈ Finset.range k, w x j) / (k : ℝ)) atTop
      (𝓝 (μ x)))
    (θ0 : Fin M → ℝ) (hθ0 : ∀ x, θ0 x ∈ Θ x) (xs : ℕ → Fin M)
    (hxs : IsBOLD Fam θ0 w xs)
    (hcons : ∀ x : Fin M, Tendsto (fun n => sampleCount xs n x) atTop atTop) :
    Tendsto (fun n => balanceSum Fam (sampleCount xs n) (sampleMean θ0 w xs n) xstar) atTop
      (𝓝 1) := by sorry

end BOLDSelect.Balance
