-- Prove2me | Theorems.hex_c4.hex_3c.Thm_BOLDSelect_Balance_bold_poisson_eventual_correct_selection_probability_upper_bound
-- name    : BOLDSelect.Balance.bold_poisson_eventual_correct_selection_probability_upper_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T21:12:37.963334+00:00
-- url     : https://prove2.me/theorems/c43c7f47-aa3b-5c02-89f9-689f741ba23d
-- title:
--   Poisson BOLD: $\mathbb P(\text{eventually } x^*\in\arg\max\theta^n)\le 1-e^{-\mu_{x^*}}\prod_{y\ne x^*}(1-e^{-\mu_y})$
-- statement:
--   For Poisson outputs, the probability that BOLD eventually selects the best alternative forever is at most $1-e^{-\mu_{x^*}}\prod_{y\ne x^*}(1-e^{-\mu_y})$.
--
--   Let there be $M>2$ alternatives whose outputs are Poisson with distinct positive means $\mu_x>0$, and let $x^*$ be the unique best alternative. Let $\{W^k_x\}$ be independent observations with $W^k_x\sim\mathrm{Poisson}(\mu_x)$. Let $x^0,x^1,\dots$ be any run of BOLD (Figure 1) on these observations, started from an initial vector $\theta^0$ with all $\theta^0_x>0$, and write $\theta^n_x$ for the sample means. Then
--
--   $$
--   \mathbb P\big(x^*\in\arg\max_x\theta^n_x\ \text{for all sufficiently large } n\big)\ \le\ 1-e^{-\mu_{x^*}}\prod_{y\ne x^*}\big(1-e^{-\mu_y}\big).
--   $$
--
--   For a consistent allocation rule (Theorem 1 of the paper, p. 3374), the sample means converge to the true means, so correct selection holds eventually with probability $1$. For Poisson BOLD, correct selection fails forever after some finite time with at least the explicit probability above. This is the almost-sure counterpart of the asymptotic lower bound on the probability of incorrect selection.
--
--   **Formalization Note** No measurability of the allocation decisions is assumed: the probability on the left is an outer measure, and the bound holds for it. The family is $\theta\mapsto\mathrm{Poisson}(\theta)$ pushed forward to $\mathbb R$, with a Dirac mass at $\theta\le0$. `IsBOLD` allows arbitrary tie-breaking.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 2: probability of incorrect selection and correct selection x^{*,n} = x^*, p. 3369; problem (2), p. 3370; BOLD Figure 1 and condition (12), p. 3372; Section 4: discussion of convergence rates, p. 3373, and Theorem 1 (consistency), p. 3374; Poisson family

import Theorems.hex_8d.hex_31.Thm_BOLDSelect_Balance_rateI_poisson
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem bold_poisson_eventual_correct_selection_probability_upper_bound
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (μ : Fin M → ℝ) (hμ : Function.Injective μ) (hμpos : ∀ x, 0 < μ x)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (hθ0 : ∀ x, 0 < θ0 x) (X : ℕ → Ω → Fin M)
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    P {ω | ∀ᶠ n in atTop, xstar ∈
        argmaxSet (sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n)} ≤
      1 - ENNReal.ofReal (Real.exp (-μ xstar) * ∏ y ∈ Finset.univ.erase xstar,
        (1 - Real.exp (-μ y))) := by sorry

end BOLDSelect.Balance
