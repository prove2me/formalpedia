-- Prove2me | Theorems.hex_98.hex_f9.Thm_BOLDSelect_Balance_bold_gammaRate_increment_lil_gaussian
-- name    : BOLDSelect.Balance.bold_gammaRate_increment_lil_gaussian
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:56:40.313901+00:00
-- url     : https://prove2.me/theorems/98f985e0-dddc-53e6-8b0f-3059ec06984e
-- title:
--   Normal case under BOLD: $\Gamma^n/n$ increments are $O(\sqrt{\log\log n/n})$ over $O(\sqrt{n\log\log n})$ windows
-- statement:
--   For normal sampling distributions under BOLD, the rescaled statistics $\Gamma^n_{x,y}/n$ of (11) change by only $O(\sqrt{\log\log n/n})$ over windows of length $O(\sqrt{n\log\log n})$, almost surely.
--
--   Let $M>2$ alternatives have normal sampling distributions $F_x=\mathcal N(\mu_x,\lambda_x^2)$, $\lambda_x^2>0$, with distinct means. Run BOLD (Figure 1) on independent samples, with arbitrary initial estimates $\theta^0$. Let $\Gamma^n_{x,y}=N^n_xI_x(u^n_{x,y};\theta^n_x)+N^n_yI_y(u^n_{x,y};\theta^n_y)$ be the statistic (11) at time $n$. Then, almost surely, the following holds for every $K\ge0$. There is a constant $C$ such that for all sufficiently large $n$, every $m\le K\sqrt{n\log\log n}$ and all alternatives $x,y$,
--
--   $$
--   \left|\frac{\Gamma^{n+m}_{x,y}}{n}-\frac{\Gamma^n_{x,y}}{n}\right|\le C\sqrt{\frac{\log\log n}{n}} .
--   $$
--
--   In the proof outline of Theorem 4 (p. 3375), after bounding the number of periods between samples of interest by $O(\sqrt{n\log\log n})$, the source argues that "the ratios $\Gamma^n_{x^*,y}/\Gamma^n_{x^*,z}$ can only change by 'small' increments (that vanish to zero) around the level 1". This theorem gives that increment estimate, with the rate $O(\sqrt{\log\log n/n})$, for normal sampling distributions. Since $\Gamma^n_{x,y}/n$ is bounded below by a positive constant for large $n$ when $\mu_x\neq\mu_y$, the ratios inherit the same rate.
--
--   **Formalization Note** The normal family is $\mathrm{Fam}_x(\theta)=\mathcal N(\theta,s_x)$ with `s x ≠ 0`. The statistic (11) is `gammaRate`, computed in $[0,\infty]$; it is finite here, so its `toReal` is taken. Both statistics are divided by the same $n$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, proof outline of Theorem 4, p. 3375 (O(sqrt(n loglog n)) bounds; ratios Gamma^n_{x*,y}/Gamma^n_{x*,z} change only by small increments); statistic (11), p. 3372; normal case, p. 3371 and p. 3375

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem bold_gammaRate_increment_lil_gaussian
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0) (hs : ∀ x, s x ≠ 0)
    (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x))
    (μ : Fin M → ℝ) (hμ : Function.Injective μ)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (X : ℕ → Ω → Fin M)
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    ∀ᵐ ω ∂P, ∀ K : ℝ, 0 ≤ K → ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
      (m : ℝ) ≤ K * Real.sqrt (n * Real.log (Real.log n)) → ∀ x y,
      |(gammaRate Fam (sampleCount (fun m => X m ω) (n + m))
          (sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) (n + m)) x y).toReal / n -
        (gammaRate Fam (sampleCount (fun m => X m ω) n)
          (sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n) x y).toReal / n|
        ≤ C * Real.sqrt (Real.log (Real.log n) / n) := by sorry

end BOLDSelect.Balance
