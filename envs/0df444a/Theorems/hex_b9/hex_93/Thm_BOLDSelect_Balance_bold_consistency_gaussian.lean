-- Prove2me | Theorems.hex_b9.hex_93.Thm_BOLDSelect_Balance_bold_consistency_gaussian
-- name    : BOLDSelect.Balance.bold_consistency_gaussian
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T02:15:01.910155+00:00
-- url     : https://prove2.me/theorems/b9936392-7617-548f-96a2-bbbc13559e06
-- title:
--   BOLD is consistent for normal sampling distributions
-- statement:
--   Let $M>2$ alternatives have normal sampling distributions: alternative $x$ is sampled from $\mathcal N(\mu_x,\lambda_x^2)$ with $\lambda_x^2>0$, and the means $\mu_x$ are distinct. The observations $W^k_x$ ($x$ an alternative, $k\ge0$) are mutually independent with these laws. Let $(x^n)$ be any run of BOLD (Figure 1) that uses the normal plug-in rate functions $I_x(u;\theta)=(u-\theta)^2/(2\lambda_x^2)$, starting from arbitrary initial means $\theta^0$. Write $N^n_x$ for the number of samples of $x$ among the first $n$ allocations.
--
--   Then, almost surely, every alternative is sampled infinitely often:
--
--   $$
--   N^n_x\longrightarrow\infty\qquad\text{for every }x .
--   $$
--
--   This is Theorem 1 of the source (statistical consistency of BOLD) for normal sampling distributions, without further assumptions. It is the first step of the analysis, since it makes every sample mean converge to its true mean.
--
--   **Formalization Note** The family is `Fam x θ = gaussianReal θ (s x)` with nonzero variances `s x`.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §4, Theorem 1, p. 3374, specialized to the normal example of §2, p. 3371.

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem bold_consistency_gaussian
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0) (hs : ∀ x, s x ≠ 0)
    (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x))
    (μ : Fin M → ℝ) (hμ : Function.Injective μ)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (X : ℕ → Ω → Fin M)
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    ∀ᵐ ω ∂P, ∀ x : Fin M,
      Tendsto (fun n => sampleCount (fun m => X m ω) n x) atTop atTop := by sorry

end BOLDSelect.Balance
