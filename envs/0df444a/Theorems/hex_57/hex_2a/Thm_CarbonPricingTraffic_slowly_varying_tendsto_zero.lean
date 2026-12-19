-- Prove2me | Theorems.hex_57.hex_2a.Thm_CarbonPricingTraffic_slowly_varying_tendsto_zero
-- name    : CarbonPricingTraffic.slowly_varying_tendsto_zero
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:15:09.48947+00:00
-- url     : https://prove2.me/theorems/572aad4d-6dbc-5da5-a746-93d967f4f389
-- title:
--   Slowly varying, infinitely often small, summable-weighted sequences tend to zero
-- statement:
--   This is a deterministic convergence lemma of stochastic-approximation type. It turns "the error is infinitely often small" into "the error tends to zero" when the error varies slowly relative to the step sizes.
--
--   Let $(a_k)_{k\ge0}$ and $(\alpha_k)_{k\ge0}$ be sequences of nonnegative reals, and let $K>0$ and $S$ be constants. Assume:
--
--   1. **Slow variation:** $|a_{k+1}-a_k|\le K\,\alpha_k$ for every $k$.
--   2. **Bounded weighted sums:** $\sum_{k<n}\alpha_k a_k\le S$ for every $n$.
--   3. **Infinitely often small:** for every $\varepsilon>0$ and every $n_0$ there is $k\ge n_0$ with $a_k<\varepsilon$.
--
--   Then
--   $$\lim_{k\to\infty}a_k=0 .$$
--
--   In applications, $a_k$ is the error of an iterative scheme with step sizes $\alpha_k$. A Fejér-type inequality gives condition 2, and with $\sum_k\alpha_k=\infty$ it also gives condition 3. Lipschitz dependence of the error on the iterate gives condition 1. The step sizes do not need to tend to zero.
--
--   This lemma is the analytic core of the flow-convergence results for variable-step trial-and-error pricing, [without](p2m:theorem/159fde75-474f-5c6f-a3d7-4251b0a686d2) and [with](p2m:theorem/9e3cd837-2740-553c-a966-5c9ab837dd87) price corridors.
-- source:
--   Auxiliary real-analysis lemma used for variable-step trial-and-error pricing in Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280, Section 7 (Conclusion), p. 40 (robust pricing rules)

import Mathlib

namespace CarbonPricingTraffic

/-- If `a_k ≥ 0` varies by at most `K α_k` per step, `Σ α_k a_k` is bounded, and `a_k` is infinitely often below every `ε > 0`, then `a_k → 0`. -/
theorem slowly_varying_tendsto_zero (a α : ℕ → ℝ) (K S : ℝ) (ha : ∀ k, 0 ≤ a k) (hα : ∀ k, 0 ≤ α k)
    (hK : 0 < K) (hstep : ∀ k, |a (k + 1) - a k| ≤ K * α k)
    (hsum : ∀ n, ∑ k ∈ Finset.range n, α k * a k ≤ S)
    (hinf : ∀ ε > 0, ∀ n₀ : ℕ, ∃ k ≥ n₀, a k < ε) :
    Filter.Tendsto a Filter.atTop (nhds 0) := by sorry

end CarbonPricingTraffic
