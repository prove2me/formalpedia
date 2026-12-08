-- Prove2me | Theorems.hex_69.hex_df.Thm_BOLDSelect_Balance_bold_gamma_expected_allocation_tendsto_optimal
-- name    : BOLDSelect.Balance.bold_gamma_expected_allocation_tendsto_optimal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T21:07:46.604473+00:00
-- url     : https://prove2.me/theorems/69dff07c-f45e-5a63-8acd-8f2639bd40c7
-- title:
--   Gamma BOLD: expected sampling proportions converge to an optimal allocation
-- statement:
--   For gamma outputs with known shapes, the expected fraction of the budget that BOLD allocates to each alternative converges to an optimal allocation of problem (2).
--
--   Let there be $M>2$ alternatives whose outputs are gamma distributed with known shape $k_x>0$ and unknown mean $\mu_x>0$, i.e. $\mathrm{Gamma}(k_x,\ \text{rate }k_x/\mu_x)$. Assume the means are distinct, with unique best alternative $x^*$. Let $\{W^k_x\}$ be independent observations with these laws. Let $x^0,x^1,\dots$ be any measurable run of BOLD (Figure 1) from positive initial means $\theta^0_x>0$, and write $N^n_x$ for the sample counts. Then there is an allocation $\alpha$ with $\alpha_x>0$ and $\sum_x\alpha_x=1$ that is optimal for problem (2): for every allocation $\beta\ge0$ with $\sum_x\beta_x=1$,
--
--   $$
--   \min_{y\ne x^*}G_y(\beta)\ \le\ \min_{x\ne x^*}G_x(\alpha),\qquad G_x(\alpha)=\inf_{v\in[\mu_x,\mu_{x^*}]}\big(\alpha_{x^*}I_{x^*}(v;\mu_{x^*})+\alpha_xI_x(v;\mu_x)\big),
--   $$
--
--   where $G_x$ is the pairwise rate (4). Moreover, for every alternative $x$,
--
--   $$
--   \lim_{n\to\infty}\mathbb E\Big[\frac{N^n_x}{n}\Big]=\alpha_x .
--   $$
--
--   The paper shows that BOLD learns the optimal allocation with probability 1 (Section 4, p. 3373). This is the corresponding statement in expectation for gamma outputs, a family that includes exponential outputs ($k_x=1$).
--
--   **Formalization Note** The family is `gammaMeasure (k x) (k x / θ)` for $\theta>0$, with a Dirac mass at $\theta\le0$. The rates are computed in $[0,\infty]$, and the decisions `X n` are assumed measurable.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, problem (2), p. 3370; pairwise rate (4), p. 3371; BOLD Figure 1, p. 3372; Section 4: 'BOLD learns the solution to (5)-(6), with probability 1', p. 3373; gamma family with known shape

import Mathlib
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem bold_gamma_expected_allocation_tendsto_optimal
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ) (k : Fin M → ℝ) (hk : ∀ x, 0 < k x)
    (hFam : ∀ x θ, Fam x θ = if 0 < θ then gammaMeasure (k x) (k x / θ) else Measure.dirac θ)
    (μ : Fin M → ℝ) (hμ : Function.Injective μ) (hμpos : ∀ x, 0 < μ x)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (hθ0 : ∀ x, 0 < θ0 x) (X : ℕ → Ω → Fin M) (hXm : ∀ n, Measurable (X n))
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    ∃ α : Fin M → ℝ, (∀ x, 0 < α x) ∧ ∑ x, α x = 1 ∧
      (∀ β : Fin M → ℝ, (∀ x, 0 ≤ β x) → ∑ x, β x = 1 → ∀ x, x ≠ xstar → ∃ y, y ≠ xstar ∧
        (⨅ v ∈ Icc (μ y) (μ xstar), ENNReal.ofReal (β xstar) * rateE Fam xstar v (μ xstar) +
          ENNReal.ofReal (β y) * rateE Fam y v (μ y)) ≤
        (⨅ v ∈ Icc (μ x) (μ xstar), ENNReal.ofReal (α xstar) * rateE Fam xstar v (μ xstar) +
          ENNReal.ofReal (α x) * rateE Fam x v (μ x))) ∧
      ∀ x : Fin M,
        Tendsto (fun n => ∫ ω, (sampleCount (fun m => X m ω) n x : ℝ) / n ∂P) atTop
          (𝓝 (α x)) := by sorry

end BOLDSelect.Balance
