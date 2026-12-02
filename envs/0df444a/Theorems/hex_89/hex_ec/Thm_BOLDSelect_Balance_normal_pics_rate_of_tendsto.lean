-- Prove2me | Theorems.hex_89.hex_ec.Thm_BOLDSelect_Balance_normal_pics_rate_of_tendsto
-- name    : BOLDSelect.Balance.normal_pics_rate_of_tendsto
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:48:08.222781+00:00
-- url     : https://prove2.me/theorems/89ec3673-1563-5e13-ba27-a464b7337916
-- title:
--   Normal (1): $-\frac1n\log P(\mathrm{IS}_n)\to\min_{x\ne x^*}\Gamma_x(\alpha)$ when $N^n/n\to\alpha$
-- statement:
--   **Normal case of (1): the rate of the probability of incorrect selection under any allocation with $N^n/n\to\alpha$.**
--
--   Suppose the observations are normal: $W_{z,k}\sim\mathcal N(\mu_z,\lambda_z^2)$ with known variances $\lambda_z^2>0$, all mutually independent. Suppose $x^*$ is the unique best alternative, so $\mu_x<\mu_{x^*}$ for all $x\ne x^*$, and assume there is at least one $x\ne x^*$. Let the sample sizes $N^n_z$ be deterministic with
--   $$\frac{N^n_z}{n}\to\alpha_z>0\qquad\text{for every }z,$$
--   and let $\theta^n_z$ be the sample mean of the first $N^n_z$ observations of $z$. Then the probability of incorrect selection, $P(\mathrm{IS}_n)=P(\exists\,x\ne x^*:\ \theta^n_{x^*}<\theta^n_x)$, satisfies
--   $$-\frac1n\log P(\mathrm{IS}_n)\longrightarrow\Gamma(\alpha;\mu)=\min_{x\ne x^*}\frac{(\mu_{x^*}-\mu_x)^2}{2\left(\lambda_{x^*}^2/\alpha_{x^*}+\lambda_x^2/\alpha_x\right)}.$$
--
--   This is the convergence-rate statement (1) of Glynn and Juneja (2004), as recalled in Section 2 of the paper, for normal sampling distributions. It is combined with the decomposition $\Gamma(\alpha;\mu)=\min_{x\ne x^*}\Gamma_x$ and the closed form (8). It holds for allocations whose proportions only converge to $\alpha$, which is the setting the paper alludes to ("only minor technical nuisances are needed to handle the case where $N^n_x/n\to\alpha_x$"). It generalizes `normal_pics_rate`, which assumed $N^n_x=\alpha_xn$ exactly.
--
--   **Formalization Note.** The variances are `s z` $=\lambda_z^2$, `Fam z θ = gaussianReal θ (s z)`, and the minimum over $x\ne x^*$ is an infimum over the subtype `{x // x ≠ xstar}`.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 2, pp. 3369-3371: eq. (1) −(1/n) log P(IS) → Γ(α; μ) (Glynn and Juneja 2004), Γ(α; μ) = min_{x≠x*} Γ_x via eq. (3), the remark on allocations with N^n_x/n → α_x, and the normal closed form (8)

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem normal_pics_rate_of_tendsto {M : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0)
    (hs : ∀ x, s x ≠ 0) (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x)) (μ : Fin M → ℝ)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar) (hne : ∃ x, x ≠ xstar)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (N : Fin M → ℕ → ℕ) (α : Fin M → ℝ) (hα : ∀ x, 0 < α x)
    (hN : ∀ x, Tendsto (fun n : ℕ => (N x n : ℝ) / n) atTop (𝓝 (α x))) :
    Tendsto (fun n : ℕ => -Real.log (P.real {ω | ∃ x, x ≠ xstar ∧
        (∑ k ∈ Finset.range (N xstar n), W xstar k ω) / N xstar n <
          (∑ k ∈ Finset.range (N x n), W x k ω) / N x n}) / n) atTop
      (𝓝 (⨅ x : {x : Fin M // x ≠ xstar}, (μ xstar - μ x) ^ 2 /
        (2 * ((s xstar : ℝ) / α xstar + (s x : ℝ) / α x)))) := by sorry

end BOLDSelect.Balance
