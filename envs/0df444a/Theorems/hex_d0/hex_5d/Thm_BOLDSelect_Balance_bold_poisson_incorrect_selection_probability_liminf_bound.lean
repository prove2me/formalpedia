-- Prove2me | Theorems.hex_d0.hex_5d.Thm_BOLDSelect_Balance_bold_poisson_incorrect_selection_probability_liminf_bound
-- name    : BOLDSelect.Balance.bold_poisson_incorrect_selection_probability_liminf_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T20:36:28.720003+00:00
-- url     : https://prove2.me/theorems/d05dc39a-896c-5116-9d99-6f6bad6b9697
-- title:
--   Poisson BOLD: $\liminf_n \mathbb P(x^*\notin\arg\max\theta^n)\ge e^{-\mu_{x^*}}\prod_{y\ne x^*}(1-e^{-\mu_y})$
-- statement:
--   For Poisson outputs, the probability of incorrect selection of BOLD has an explicit, strictly positive asymptotic lower bound.
--
--   Let there be $M>2$ alternatives whose outputs are Poisson with distinct positive means $\mu_x>0$, and let $x^*$ be the unique best alternative. Let $\{W^k_x\}$ be independent observations with $W^k_x\sim\mathrm{Poisson}(\mu_x)$. Let $x^0,x^1,\dots$ be any run of BOLD (Figure 1) on these observations, started from an initial vector $\theta^0$ with all $\theta^0_x>0$, and write $\theta^n_x$ for the sample means. Then
--
--   $$
--   \liminf_{n\to\infty}\ \mathbb P\big(x^*\notin\arg\max_x\theta^n_x\big)\ \ge\ e^{-\mu_{x^*}}\prod_{y\ne x^*}\big(1-e^{-\mu_y}\big)\ >\ 0 .
--   $$
--
--   The right side is the probability that the first observation of $x^*$ is $0$ while the first observation of every other alternative is positive. The paper targets an exponentially small probability of incorrect selection $\mathbb P(x^{*,n}\ne x^*)$, and its analysis rests on Theorem 1 (p. 3374), $N^n_x\to\infty$ for all $x$. For the Poisson family, this probability instead stays above an explicit constant. For example, with $\mu_{x^*}=1$ and two competitors of means $1/2$ and $1/4$, the bound is $e^{-1}(1-e^{-1/2})(1-e^{-1/4})\approx0.032$.
--
--   **Formalization Note** The observations are an `ObsArray` with laws `Fam x (μ x)`, and `X · ω` is a BOLD run for every $\omega$, with arbitrary tie-breaking. The family is $\theta\mapsto\mathrm{Poisson}(\theta)$ pushed forward to $\mathbb R$, with a Dirac mass at $\theta\le0$. The $\liminf$ is taken in $[0,\infty]$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 2: probability of incorrect selection and correct selection x^{*,n} = x^*, p. 3369; problem (2), p. 3370; BOLD Figure 1 and condition (12), p. 3372; Section 4: discussion of convergence rates, p. 3373, and Theorem 1 (consistency), p. 3374; Poisson family

import Theorems.hex_8d.hex_31.Thm_BOLDSelect_Balance_rateI_poisson
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem bold_poisson_incorrect_selection_probability_liminf_bound
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (μ : Fin M → ℝ) (hμ : Function.Injective μ) (hμpos : ∀ x, 0 < μ x)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (hθ0 : ∀ x, 0 < θ0 x) (X : ℕ → Ω → Fin M)
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    ENNReal.ofReal (Real.exp (-μ xstar) * ∏ y ∈ Finset.univ.erase xstar, (1 - Real.exp (-μ y))) ≤
      liminf (fun n => P {ω | xstar ∉
        argmaxSet (sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n)}) atTop := by sorry

end BOLDSelect.Balance
