-- Prove2me | Theorems.hex_58.hex_c3.Thm_BOLDSelect_Balance_bold_consistency_or_degenerate
-- name    : BOLDSelect.Balance.bold_consistency_or_degenerate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T23:15:57.058906+00:00
-- url     : https://prove2.me/theorems/58c36db3-721b-52e9-98b9-aeb511e35b5e
-- title:
--   BOLD is consistent outside one degenerate configuration
-- statement:
--   Work in the setting of Theorem 1 of the paper. There are $M>2$ alternatives, and alternative $x$ has the sampling family $F_x(\theta)$, where $\theta$ is its mean parameter. The true means $\mu_x$ are pairwise distinct, and each lies in the interior of its box $H_x=[a_x,b_x]$. The parameter-space convention and Assumptions 1–3 hold. The observations $W_x^{k}$ lie in $\Theta_x$ and satisfy the strong law of large numbers along the given path, $\frac1k\sum_{j\le k}W_x^j\to\mu_x$, and the initial means satisfy $\theta^0_x\in\Theta_x$. Let $x^0,x^1,\dots$ be a run of BOLD (Figure 1) on this path, with sample sizes $N^n_x$ and sample means $\theta^n_x$. Then at least one of the following holds:
--
--   1. $N^n_x\to\infty$ for every alternative $x$ (consistency); or
--   2. (degenerate configuration) there is an alternative $s$ with $N^n_s\to\infty$, every other alternative is sampled only finitely often, and some other alternative $z\ne s$ has its frozen sample mean exactly equal to $\mu_s$, i.e. eventually
--
--   $$\theta^n_z=\mu_s .$$
--
--   This is the proof of Theorem 1 (§4) carried out in every case except one that the paper's argument does not address: a single alternative is sampled infinitely often, and the frozen sample mean of another alternative coincides with its true mean. In all other cases, the argument of the paper (balance terms against frozen alternatives blow up or vanish, $\Gamma$ against frozen alternatives stays bounded, $\Gamma$ between infinitely sampled alternatives diverges) yields a contradiction.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §4 p. 3374, Theorem 1 and its proof

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace BOLDSelect.Balance

theorem bold_consistency_or_degenerate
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
    (∀ x : Fin M, Tendsto (fun n => sampleCount xs n x) atTop atTop) ∨
      ∃ s : Fin M, Tendsto (fun n => sampleCount xs n s) atTop atTop ∧
        (∀ x, x ≠ s → ∃ K : ℕ, ∀ᶠ n in atTop, sampleCount xs n x = K) ∧
        ∃ z, z ≠ s ∧ ∀ᶠ n in atTop, sampleMean θ0 w xs n z = μ s := by sorry

end BOLDSelect.Balance
