-- Prove2me | Theorems.hex_6a.hex_1d.Thm_BOLDSelect_Balance_bold_individual_balance_rate_gaussian
-- name    : BOLDSelect.Balance.bold_individual_balance_rate_gaussian
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T14:39:41.138297+00:00
-- url     : https://prove2.me/theorems/6a1da35e-de19-58d9-8df8-50fb800c7b65
-- title:
--   Normal BOLD: $|\Gamma^n_{x^*,y}/\Gamma^n_{x^*,z}-1|=O(\sqrt{\log\log n/n})$ a.s. (Theorem 4 with rate)
-- statement:
--   This is Theorem 4 of the paper (individual balance (6) is learned by BOLD), specialised to normal sampling distributions and strengthened by an explicit rate of convergence.
--
--   Let $F_x=\mathcal N(\theta,\lambda_x^2)$ with known variances $\lambda_x^2>0$, and let $M>2$. The true means $\mu_x$ are distinct, with unique best alternative $x^*$. Let $x^0,x^1,\dots$ be a run of BOLD on independent observations $W_{x,k}\sim\mathcal N(\mu_x,\lambda_x^2)$. In the normal case,
--   $$
--   \Gamma^n_{x^*,x}=\frac{(\theta^n_x-\theta^n_{x^*})^2}{2\big(\lambda_{x^*}^2/N^n_{x^*}+\lambda_x^2/N^n_x\big)} .
--   $$
--   Then, almost surely, there is a constant $C$ such that for all sufficiently large $n$ and all suboptimal $y,z$,
--   $$
--   \left|\frac{\Gamma^n_{x^*,y}}{\Gamma^n_{x^*,z}}-1\right|\le C\sqrt{\frac{\log\log n}{n}} .
--   $$
--   (The statement uses $2\Gamma^n_{x^*,x}$, which leaves the ratio unchanged.)
--
--   Theorem 4 asserts only that the ratio tends to $1$. The proof outline on p. 3375 suggests why it converges at the rate of the sample means. The gaps between samples of $z$ are $O(\sqrt{n\log\log n})$, so between the last sample of $z$ and stage $n$ the rates move only by a relative $O(\sqrt{\log\log n/n})$. At a sample of $z$, rule (13) forces $\Gamma_{x^*,z}\le\Gamma_{x^*,y}$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Theorem 4, p. 3374, and its proof outline, p. 3375 (ratios Gamma^n_{x*,y}/Gamma^n_{x*,z} change by small increments around level 1); BOLD rule (13), p. 3372; normal case of Chen and Ryzhov (2019b), cited p. 3375.

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem bold_individual_balance_rate_gaussian
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0) (hs : ∀ x, s x ≠ 0)
    (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x))
    (μ : Fin M → ℝ) (hμ : Function.Injective μ)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (X : ℕ → Ω → Fin M)
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ y z : Fin M, y ≠ xstar → z ≠ xstar →
      |((sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n y -
              sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n xstar) ^ 2 /
            ((s xstar : ℝ) / sampleCount (fun m => X m ω) n xstar +
              (s y : ℝ) / sampleCount (fun m => X m ω) n y)) /
          ((sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n z -
              sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n xstar) ^ 2 /
            ((s xstar : ℝ) / sampleCount (fun m => X m ω) n xstar +
              (s z : ℝ) / sampleCount (fun m => X m ω) n z)) - 1|
        ≤ C * Real.sqrt (Real.log (Real.log n) / n) := by sorry

end BOLDSelect.Balance
