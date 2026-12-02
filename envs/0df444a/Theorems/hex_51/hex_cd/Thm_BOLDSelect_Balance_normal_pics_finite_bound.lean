-- Prove2me | Theorems.hex_51.hex_cd.Thm_BOLDSelect_Balance_normal_pics_finite_bound
-- name    : BOLDSelect.Balance.normal_pics_finite_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:29:32.407062+00:00
-- url     : https://prove2.me/theorems/51cda520-6968-5212-9a05-7e61eb9121df
-- title:
--   Normal: $P(\mathrm{IS})\le\sum_{x\ne x^*}e^{-\Gamma_x(N_{x^*},N_x)}$ for every static allocation
-- statement:
--   **Normal case: a finite-sample bound on the probability of incorrect selection.**
--
--   Suppose the observations are normal: $W_{z,k}\sim\mathcal N(\mu_z,\lambda_z^2)$ with known variances $\lambda_z^2>0$, all mutually independent. Suppose $x^*$ is the unique best alternative, so $\mu_x<\mu_{x^*}$ for $x\ne x^*$. Fix a static allocation of $N_z\ge1$ samples to each alternative $z$, and let $\theta_z$ be the sample mean of the first $N_z$ observations of $z$. Then
--   $$P\big(\exists\,x\ne x^*:\ \theta_{x^*}\le\theta_x\big)\le\sum_{x\ne x^*}\exp\big(-\Gamma_x(N_{x^*},N_x;\mu)\big),\qquad \Gamma_x(N_{x^*},N_x;\mu)=\frac{(\mu_{x^*}-\mu_x)^2}{2\left(\lambda_{x^*}^2/N_{x^*}+\lambda_x^2/N_x\right)}.$$
--
--   The event on the left contains the incorrect-selection event $\{\exists x\ne x^*:\ \theta_{x^*}<\theta_x\}$ of (1). For an allocation $N=\alpha n$, the bound gives
--   $$P(\text{IS})\le(M-1)\,e^{-n\min_{x\ne x^*}\Gamma_x(\alpha_{x^*},\alpha_x;\mu)}$$
--   for every $n$. This is a non-asymptotic counterpart of the rate statement (1), $-\frac1n\log P(\text{IS})\to\Gamma(\alpha;\mu)=\min_{x\ne x^*}\Gamma_x$, in which the probability of incorrect selection is governed by the slowest pairwise comparison.
--
--   **Formalization Note.** The variances are `s z` $=\lambda_z^2$, and `Fam z θ = gaussianReal θ (s z)`. The sample sizes `N` are deterministic.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 2, pp. 3369-3371: eq. (1) (rate of the probability of incorrect selection), eq. (3) and the remark that the overall error probability is governed by the slowest pairwise comparison, Γ(α; μ) = min_{x≠x*} Γ_x; normal example (8)

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem normal_pics_finite_bound {M : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0)
    (hs : ∀ x, s x ≠ 0) (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x)) (μ : Fin M → ℝ)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (N : Fin M → ℕ) (hN : ∀ x, 0 < N x) :
    P {ω | ∃ x, x ≠ xstar ∧ (∑ k ∈ Finset.range (N xstar), W xstar k ω) / N xstar ≤
        (∑ k ∈ Finset.range (N x), W x k ω) / N x} ≤
      ∑ x ∈ Finset.univ.erase xstar, ENNReal.ofReal (Real.exp (-((μ xstar - μ x) ^ 2 /
        (2 * ((s xstar : ℝ) / N xstar + (s x : ℝ) / N x))))) := by sorry

end BOLDSelect.Balance
