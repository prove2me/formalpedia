-- Prove2me | Theorems.hex_94.hex_f8.Thm_BOLDSelect_Balance_bold_learns_normal_pics_optimal_allocation
-- name    : BOLDSelect.Balance.bold_learns_normal_pics_optimal_allocation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T14:46:13.475461+00:00
-- url     : https://prove2.me/theorems/94f8cc71-115e-50ba-868b-e0c6533611f8
-- title:
--   Normal: BOLD learns the allocation with the fastest PICS decay rate (1)
-- statement:
--   **For normal outputs, BOLD learns the static allocation with the fastest exponential decay of the probability of incorrect selection.**
--
--   Consider $M>2$ normal systems. The observations $W_{x,k}\sim\mathcal N(\mu_x,s_x)$ are mutually independent with known variances $s_x>0$, the means are distinct, and $x^*$ is the best system. Let $X_1,X_2,\dots$ be the sampling decisions of the BOLD policy, and let $N^n_x(\omega)$ be the number of samples of $x$ among the first $n$ decisions. For an allocation $\gamma$ with positive entries set
--   $$E(\gamma)=\min_{x\ne x^*}\frac{(\mu_{x^*}-\mu_x)^2}{2\,(s_{x^*}/\gamma_{x^*}+s_x/\gamma_x)},$$
--   the objective $\Gamma(\gamma;\mu)$ of problem (2) for normal outputs. Then there is a probability vector $\alpha$ with all $\alpha_x>0$ such that:
--
--   1. $E(\beta)\le E(\alpha)$ for every probability vector $\beta$ with positive entries;
--   2. every static sampling scheme with $N^n_x/n\to\alpha_x$ has PICS decay rate $E(\alpha)$:
--   $$-\frac1n\log P\big(\exists x\ne x^*:\theta^n_{x^*}<\theta^n_x\big)\to E(\alpha);$$
--   3. almost surely, BOLD's empirical sampling proportions converge to $\alpha$: $N^n_x(\omega)/n\to\alpha_x$ for all $x$.
--
--   So the allocation learned by BOLD is the one with the largest large-deviations rate (1) of the probability of incorrect selection. This connects the convergence results of Section 3 (pp. 3371–3374) for normal outputs, where the limit satisfies the optimality conditions (7)–(8), to the original objective (1)–(2) on p. 3369.
--
--   **Formalization Note.** The normal law is `gaussianReal θ (s x)`, where `s x` is the variance, and BOLD is the predicate `IsBOLD`. The event of incorrect selection uses the strict inequality, as in the normal PICS-rate result it relies on. $E$ is introduced by a `let`.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 2, p. 3369: eqs. (1)-(2) (PICS rate and its maximization) and pp. 3370-3371 normal optimality conditions (7)-(8); Section 3, pp. 3371-3374 (BOLD learns the optimal allocation), normal outputs

import Theorems.hex_f2.hex_ef.Thm_BOLDSelect_Balance_bold_learns_normal_optimal_allocation
import Theorems.hex_89.hex_ec.Thm_BOLDSelect_Balance_normal_pics_rate_of_tendsto
import Theorems.hex_e7.hex_d8.Thm_BOLDSelect_Balance_normal_balance_conditions_optimal

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem bold_learns_normal_pics_optimal_allocation
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0) (hs : ∀ x, s x ≠ 0)
    (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x))
    (μ : Fin M → ℝ) (hμ : Function.Injective μ)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (X : ℕ → Ω → Fin M)
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    let E : (Fin M → ℝ) → ℝ := fun γ => ⨅ x : {x : Fin M // x ≠ xstar},
      (μ xstar - μ x) ^ 2 / (2 * ((s xstar : ℝ) / γ xstar + (s x : ℝ) / γ x))
    ∃ α : Fin M → ℝ, (∀ x, 0 < α x) ∧ ∑ x, α x = 1 ∧
      (∀ β : Fin M → ℝ, (∀ x, 0 < β x) → ∑ x, β x = 1 → E β ≤ E α) ∧
      (∀ N : Fin M → ℕ → ℕ, (∀ x, Tendsto (fun n : ℕ => (N x n : ℝ) / n) atTop (𝓝 (α x))) →
        Tendsto (fun n : ℕ => -Real.log (P.real {ω | ∃ x, x ≠ xstar ∧
          (∑ k ∈ Finset.range (N xstar n), W xstar k ω) / N xstar n <
            (∑ k ∈ Finset.range (N x n), W x k ω) / N x n}) / n) atTop (𝓝 (E α))) ∧
      ∀ᵐ ω ∂P, ∀ x : Fin M,
        Tendsto (fun n => (sampleCount (fun m => X m ω) n x : ℝ) / n) atTop (𝓝 (α x)) := by sorry

end BOLDSelect.Balance
