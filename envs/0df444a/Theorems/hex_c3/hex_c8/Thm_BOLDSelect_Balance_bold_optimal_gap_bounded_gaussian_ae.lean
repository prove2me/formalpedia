-- Prove2me | Theorems.hex_c3.hex_c8.Thm_BOLDSelect_Balance_bold_optimal_gap_bounded_gaussian_ae
-- name    : BOLDSelect.Balance.bold_optimal_gap_bounded_gaussian_ae
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:34:35.685152+00:00
-- url     : https://prove2.me/theorems/c3c8a972-b3c0-568a-b22e-f93a3ef9b6c1
-- title:
--   Normal case: BOLD samples x* at bounded gaps, almost surely
-- statement:
--   For normal sampling distributions, BOLD samples the best alternative at uniformly bounded gaps, almost surely: there is a (path-dependent) constant $G$ such that, eventually, after every sample of $x^*$ the next sample of $x^*$ comes within $G$ steps.
--
--   Let $M>2$ alternatives have normal sampling distributions $F_x=\mathcal N(\mu_x,\lambda_x^2)$, $\lambda_x^2>0$, with distinct means and a unique best alternative $x^*$. Run BOLD (Figure 1) on independent samples, with arbitrary initial estimates $\theta^0$. Then, almost surely, there are $G,n_0\in\mathbb N$ such that for every $t_0\ge n_0$ with $x^{t_0}=x^*$ there is a time $t$ with
--   $$t_0<t\le t_0+G\quad\text{and}\quad x^t=x^* .$$
--
--   In the proof outline of Theorem 3 (p. 3375), the source bounds the number $m$ of periods between two samples of the optimal alternative by $O(\sqrt{n\log\log n})$. In the normal case this improves to $m=O(1)$ along almost every sample path, in line with the source's remark that "the normal case is much easier to handle".
--
--   **Formalization Note** The normal family is $\mathrm{Fam}_x(\theta)=\mathcal N(\theta,s_x)$ with variances `s x ≠ 0`. No further assumptions are needed: the normal family satisfies the hypotheses of the corrected Theorems 1–2.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, proof outline of Theorem 3, p. 3375 (first bullet: the number m of periods between two samples of x* is O(sqrt(n loglog n))); remark that the normal case is much easier, p. 3375; Figure 1 and condition (12), p. 3372; normal-case form (14), p. 3372

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem bold_optimal_gap_bounded_gaussian_ae
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0) (hs : ∀ x, s x ≠ 0)
    (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x))
    (μ : Fin M → ℝ) (hμ : Function.Injective μ)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (X : ℕ → Ω → Fin M)
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    ∀ᵐ ω ∂P, ∃ G n0 : ℕ, ∀ t0, n0 ≤ t0 → X t0 ω = xstar →
      ∃ t, t0 < t ∧ t ≤ t0 + G ∧ X t ω = xstar := by sorry

end BOLDSelect.Balance
