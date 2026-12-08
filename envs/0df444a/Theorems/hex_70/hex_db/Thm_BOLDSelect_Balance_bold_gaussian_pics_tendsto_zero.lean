-- Prove2me | Theorems.hex_70.hex_db.Thm_BOLDSelect_Balance_bold_gaussian_pics_tendsto_zero
-- name    : BOLDSelect.Balance.bold_gaussian_pics_tendsto_zero
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T20:54:32.498243+00:00
-- url     : https://prove2.me/theorems/70db3dff-3878-5635-aca7-b068ba31ef00
-- title:
--   Normal BOLD: the probability of incorrect selection tends to $0$
-- statement:
--   For normal outputs, the probability that BOLD selects a wrong alternative tends to zero.
--
--   Let there be $M>2$ alternatives with normal outputs $\mathcal N(\mu_x,\lambda_x^2)$, known variances $\lambda_x^2>0$ and distinct means, and let $x^*$ be the unique best alternative. Let $\{W^k_x\}$ be independent observations with $W^k_x\sim\mathcal N(\mu_x,\lambda_x^2)$. Let $x^0,x^1,\dots$ be any measurable run of BOLD (Figure 1) on these observations, started from an arbitrary initial vector $\theta^0$, and write $\theta^n_x$ for the sample means. Then
--
--   $$
--   \lim_{n\to\infty}\mathbb P\big(x^*\notin\arg\max_x\theta^n_x\big)=0 .
--   $$
--
--   For the normal family, the consistency of BOLD (Theorem 1, p. 3374) holds, so the probability of incorrect selection $\mathbb P(x^{*,n}\ne x^*)$ (p. 3369) vanishes. This is the positive counterpart of the Poisson case, where the same probability stays bounded away from zero.
--
--   **Formalization Note** The allocation decisions `X n` are assumed measurable, so that the events have probabilities. The family is `gaussianReal θ (s x)` with variance `s x ≠ 0`. `IsBOLD` allows arbitrary tie-breaking.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 2: probability of incorrect selection P(x^{*,n} != x^*), p. 3369; BOLD Figure 1, p. 3372; Section 4: Theorem 1 (consistency), p. 3374; normal family

import Mathlib
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem bold_gaussian_pics_tendsto_zero
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0) (hs : ∀ x, s x ≠ 0)
    (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x))
    (μ : Fin M → ℝ) (hμ : Function.Injective μ)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (X : ℕ → Ω → Fin M) (hXm : ∀ n, Measurable (X n))
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    Tendsto (fun n => P {ω | xstar ∉
      argmaxSet (sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n)}) atTop (𝓝 0) := by sorry

end BOLDSelect.Balance
