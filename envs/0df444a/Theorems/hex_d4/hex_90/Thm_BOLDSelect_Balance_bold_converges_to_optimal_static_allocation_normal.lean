-- Prove2me | Theorems.hex_d4.hex_90.Thm_BOLDSelect_Balance_bold_converges_to_optimal_static_allocation_normal
-- name    : BOLDSelect.Balance.bold_converges_to_optimal_static_allocation_normal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T05:13:44.083927+00:00
-- url     : https://prove2.me/theorems/d490734f-9fb6-5fea-b7bd-626d03c3967a
-- title:
--   Normal case: BOLD converges to an optimal static allocation of problem (2)
-- statement:
--   For normal sampling distributions, BOLD's sampling proportions converge almost surely to an optimal static allocation of the large-deviations problem (2).
--
--   Let $M>2$ alternatives have normal sampling distributions $N(\mu_x,\lambda_x^2)$ with distinct means, and let $x^*$ be the best alternative. For an allocation $\gamma$ with positive entries, the large-deviations rate of the pairwise comparison between $x^*$ and $x$ is
--
--   $$
--   \Gamma_x(\gamma)=\frac{(\mu_x-\mu_{x^*})^2}{2\left(\lambda_{x^*}^2/\gamma_{x^*}+\lambda_x^2/\gamma_x\right)} ,
--   $$
--
--   and problem (2) maximises $\min_{x\ne x^*}\Gamma_x(\gamma)$ over allocations. Run BOLD on independent samples and write $N^n_x$ for the number of samples of $x$ among the first $n$. Then there is an allocation $\alpha$ with $\alpha_x>0$ and $\sum_x\alpha_x=1$ such that:
--
--   1. $\alpha$ is optimal among positive allocations: for every positive $\beta$ with $\sum_x\beta_x=1$ and every $x\ne x^*$ there is $y\ne x^*$ with $\Gamma_y(\beta)\le\Gamma_x(\alpha)$, that is, $\min_y\Gamma_y(\beta)\le\min_x\Gamma_x(\alpha)$;
--   2. almost surely, $N^n_x/n\to\alpha_x$ for every $x$.
--
--   This is the source's motivating claim that the optimal static allocation of Glynn and Juneja (2004) "can provably be learned by a computationally efficient and tuning-free sequential algorithm" (p. 3373), established for normal sampling distributions.
--
--   **Formalization Note** The variances $\lambda_x^2$ are `s x : ℝ≥0`; $N^n_x$ is `sampleCount`.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §2, problem (2) and (4), pp. 3370-3371; §4, p. 3373 ('can provably be learned by a computationally efficient and tuning-free sequential algorithm').

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem bold_converges_to_optimal_static_allocation_normal
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0) (hs : ∀ x, s x ≠ 0)
    (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x))
    (μ : Fin M → ℝ) (hμ : Function.Injective μ)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (X : ℕ → Ω → Fin M)
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    ∃ α : Fin M → ℝ, (∀ x, 0 < α x) ∧ ∑ x, α x = 1 ∧
      (∀ β : Fin M → ℝ, (∀ x, 0 < β x) → ∑ x, β x = 1 → ∀ x, x ≠ xstar →
        ∃ y, y ≠ xstar ∧
          (μ y - μ xstar) ^ 2 / (2 * ((s xstar : ℝ) / β xstar + (s y : ℝ) / β y)) ≤
          (μ x - μ xstar) ^ 2 / (2 * ((s xstar : ℝ) / α xstar + (s x : ℝ) / α x))) ∧
      ∀ᵐ ω ∂P, ∀ x : Fin M,
        Tendsto (fun n => (sampleCount (fun m => X m ω) n x : ℝ) / n) atTop (𝓝 (α x)) := by sorry

end BOLDSelect.Balance
