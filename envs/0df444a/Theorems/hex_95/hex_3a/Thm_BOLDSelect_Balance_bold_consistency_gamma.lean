-- Prove2me | Theorems.hex_95.hex_3a.Thm_BOLDSelect_Balance_bold_consistency_gamma
-- name    : BOLDSelect.Balance.bold_consistency_gamma
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T04:58:11.732359+00:00
-- url     : https://prove2.me/theorems/953a7452-3512-58ee-83a5-d1c9240ca9e8
-- title:
--   BOLD is consistent for gamma distributions (Theorem 1)
-- statement:
--   Let $M>2$ alternatives have gamma sampling distributions with known shapes $k_x>0$ and distinct means $\mu_x>0$. Write $F_x(\theta)$ for the gamma law with shape $k_x$ and mean $\theta$ (rate $k_x/\theta$); outside the parameter space, for $\theta\le0$, the member is the point mass at $\theta$. Run the BOLD algorithm of Figure 1 with positive initial estimates $\theta^0_x>0$ on independent samples $W^k_x\sim F_x(\mu_x)$, and write $N^n_x$ for the number of samples of $x$ among the first $n$.
--
--   Then, almost surely, every alternative is sampled infinitely often:
--
--   $$
--   N^n_x\to\infty\qquad\text{for every }x .
--   $$
--
--   This is Theorem 1 of the source (statistical consistency of BOLD) for gamma sampling, including the exponential case $k_x=1$, with no hypotheses beyond positivity and distinctness of the means. It follows from the platform's curvature version of the theorem together with the verification that gamma families satisfy the parameter-space convention, Assumptions 1–3, and the curvature condition.
--
--   **Formalization Note** The family is `Fam x θ = if 0 < θ then gammaMeasure (k x) (k x / θ) else dirac θ`; sample counts are `sampleCount`, and the ratio is taken in $[0,\infty]$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §4, Theorem 1, p. 3374.

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem bold_consistency_gamma
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ) (k : Fin M → ℝ) (hk : ∀ x, 0 < k x)
    (hFam : ∀ x θ, Fam x θ = if 0 < θ then gammaMeasure (k x) (k x / θ) else Measure.dirac θ)
    (μ : Fin M → ℝ) (hμ : Function.Injective μ) (hμpos : ∀ x, 0 < μ x)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (hθ0 : ∀ x, 0 < θ0 x) (X : ℕ → Ω → Fin M)
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    ∀ᵐ ω ∂P, ∀ x : Fin M,
      Tendsto (fun n => sampleCount (fun m => X m ω) n x) atTop atTop := by sorry

end BOLDSelect.Balance
