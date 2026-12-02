-- Prove2me | Theorems.hex_66.hex_b6.Thm_BOLDSelect_Balance_bold_ties_finitely_often_of_atomless
-- name    : BOLDSelect.Balance.bold_ties_finitely_often_of_atomless
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:12:02.675355+00:00
-- url     : https://prove2.me/theorems/66b69dc4-fe83-5cb0-978d-8ee8b7ada06e
-- title:
--   BOLD: strongly consistent sample means; ties (Step 1) occur finitely often (continuous sampling distributions)
-- statement:
--   For continuous sampling distributions, under BOLD the sample means are strongly consistent, and ties among them (Step 1 of Figure 1) occur only finitely often.
--
--   Let $M>2$ alternatives have sampling distributions $F_x=\mathrm{Fam}_x(\mu_x)$ with distinct means and a unique best alternative $x^*$. Suppose the standing parameter-space convention and Assumptions 1–3 of the source hold. Suppose also that every $F_x$ is continuous, $F_x(\{c\})=0$ for all $c\in\mathbb R$, and that the initial estimates are generic: $\theta^0_y\ne\mu_x$ whenever $x\ne y$. Run BOLD (Figure 1) on independent samples, and let $\theta^n_x$ be the sample mean of alternative $x$ after $n$ steps. Then, almost surely:
--
--   1. $\theta^n_x\to\mu_x$ for every $x$;
--   2. for all sufficiently large $n$, $\arg\max_x\theta^n_x=\{x^*\}$. In particular the argmax is unique, so Step 1 of Figure 1 is executed only finitely many times, and $x^{*,n}=x^*$ eventually.
--
--   This is the claim on p. 3372 of the source: Step 1 "is needed to accommodate discrete sampling distributions … However, since we assume that $\mu_x\ne\mu_y$ for any $x\ne y$, one can show that this will happen at most finitely many times as $n\to\infty$, so Step 1 does not play a major role in the asymptotic analysis of the procedure". It also gives the informal assumption "$n$ is large enough such that $x^{*,n}=x^*$" on p. 3371.
--
--   **Formalization Note** Hypotheses as in `bold_consistency_of_atomless` (Theorem 1 for continuous sampling distributions, which needs only Assumptions 1–3). Continuity of $F_x$ is formalised as atomlessness. Sample means are `sampleMean`, with initial values $\theta^0$ used before an alternative is sampled.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §3, Figure 1 Step 1 and the following paragraph, p. 3372 ('this will happen at most finitely many times'); informal assumption x^{*,n} = x^* for large n, p. 3371; Theorem 1, p. 3373; discussion of Assumption 3 (continuous distributions), p. 3374.

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory ProbabilityTheory Set Finset Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem bold_ties_finitely_often_of_atomless
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ) (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ))
    (μ : Fin M → ℝ) (hμ : Function.Injective μ)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (a b : Fin M → ℝ) (hH : ∀ x, a x < b x ∧ μ x ∈ Set.Ioo (a x) (b x))
    (Θ : Fin M → Set ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA1 : Assumption1 Fam a b) (hA2 : Assumption2 Fam a b) (hA3 : Assumption3 Fam)
    (hatom : ∀ x c, Fam x (μ x) {c} = 0)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (hθ0 : ∀ x, θ0 x ∈ Θ x) (hθ0' : ∀ x y, x ≠ y → θ0 y ≠ μ x)
    (X : ℕ → Ω → Fin M)
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    ∀ᵐ ω ∂P, (∀ x, Tendsto (fun n => sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n x)
        atTop (𝓝 (μ x))) ∧
      ∀ᶠ n in atTop, argmaxSet (sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n) = {xstar} := by sorry

end BOLDSelect.Balance
