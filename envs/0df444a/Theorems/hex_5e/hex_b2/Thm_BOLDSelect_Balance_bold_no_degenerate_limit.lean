-- Prove2me | Theorems.hex_5e.hex_b2.Thm_BOLDSelect_Balance_bold_no_degenerate_limit
-- name    : BOLDSelect.Balance.bold_no_degenerate_limit
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-11-30T23:15:56.901368+00:00
-- url     : https://prove2.me/theorems/5eb2e17e-1ee3-5658-aaa8-510f98951799
-- title:
--   BOLD cannot freeze on a mean equal to the remaining true mean
-- statement:
--   Work in the setting of Theorem 1 of the paper. There are $M>2$ alternatives, and alternative $x$ has the sampling family $F_x(\theta)$, where $\theta$ is its mean parameter. The true means $\mu_x$ are pairwise distinct, and each lies in the interior of its box $H_x=[a_x,b_x]$. The parameter-space convention and Assumptions 1–3 hold. The observations $W_x^{k}$ lie in $\Theta_x$ and satisfy the strong law of large numbers along the given path, $\frac1k\sum_{j\le k}W_x^j\to\mu_x$, and the initial means satisfy $\theta^0_x\in\Theta_x$. Let $x^0,x^1,\dots$ be a run of BOLD (Figure 1) on this path, with sample sizes $N^n_x$ and sample means $\theta^n_x$. Then the following degenerate configuration cannot occur: an alternative $s$ is sampled infinitely often ($N^n_s\to\infty$), every other alternative is sampled only finitely often, and some alternative $z\ne s$ has its frozen sample mean equal to $\mu_s$, i.e. eventually
--
--   $$\theta^n_z=\mu_s .$$
--
--   Together with `bold_consistency_or_degenerate`, this yields the pathwise form of Theorem 1. The configuration is the one case the paper's proof of Theorem 1 does not discuss. Here both the rate of $s$ at the solution of (10) and the rate of $z$ there tend to zero, so whether the balance condition (12) eventually fails depends on the second-order behaviour of the rate functions near the diagonal. For smooth families, where the rate function is locally quadratic, the ratio $I_s(u;\theta^n_s)/I_z(u;\theta^n_z)$ behaves like $(N^n_s)^{-2}$, so BOLD eventually samples $z$. It is not clear whether Assumptions 1–3 alone suffice.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §4 p. 3374, Theorem 1 (the case not covered by the published proof)

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace BOLDSelect.Balance

theorem bold_no_degenerate_limit
    {M : ℕ} (hM : 2 < M)
    (Fam : Fin M → ℝ → Measure ℝ) (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ))
    (μ : Fin M → ℝ) (hμ : Function.Injective μ)
    (a b : Fin M → ℝ) (hH : ∀ x, a x < b x ∧ μ x ∈ Set.Ioo (a x) (b x))
    (Θ : Fin M → Set ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA1 : Assumption1 Fam a b) (hA2 : Assumption2 Fam a b) (hA3 : Assumption3 Fam)
    (w : Fin M → ℕ → ℝ) (hwΘ : ∀ x k, w x k ∈ Θ x)
    (hLLN : ∀ x, Tendsto (fun k : ℕ => (∑ j ∈ Finset.range k, w x j) / (k : ℝ)) atTop
      (𝓝 (μ x)))
    (θ0 : Fin M → ℝ) (hθ0 : ∀ x, θ0 x ∈ Θ x) (xs : ℕ → Fin M)
    (hxs : IsBOLD Fam θ0 w xs) :
    ¬ ∃ s : Fin M, Tendsto (fun n => sampleCount xs n s) atTop atTop ∧
        (∀ x, x ≠ s → ∃ K : ℕ, ∀ᶠ n in atTop, sampleCount xs n x = K) ∧
        ∃ z, z ≠ s ∧ ∀ᶠ n in atTop, sampleMean θ0 w xs n z = μ s := by sorry

end BOLDSelect.Balance
