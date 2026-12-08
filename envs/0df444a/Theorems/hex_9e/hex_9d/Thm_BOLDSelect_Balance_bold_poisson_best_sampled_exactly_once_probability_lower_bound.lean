-- Prove2me | Theorems.hex_9e.hex_9d.Thm_BOLDSelect_Balance_bold_poisson_best_sampled_exactly_once_probability_lower_bound
-- name    : BOLDSelect.Balance.bold_poisson_best_sampled_exactly_once_probability_lower_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T20:39:51.826281+00:00
-- url     : https://prove2.me/theorems/9e9d021c-2188-59e7-be0a-a5c3b95e34d4
-- title:
--   Poisson BOLD: with probability at least $e^{-\mu_{x^*}}\prod_{y\ne x^*}(1-e^{-\mu_y})$ the best alternative is sampled exactly once
-- statement:
--   For Poisson outputs, with probability at least $e^{-\mu_{x^*}}\prod_{y\ne x^*}(1-e^{-\mu_y})$, BOLD samples the best alternative exactly once in the whole run.
--
--   Let there be $M>2$ alternatives whose outputs are Poisson with distinct positive means $\mu_x>0$, and let $x^*$ be the unique best alternative. Let $\{W^k_x\}$ be independent observations with $W^k_x\sim\mathrm{Poisson}(\mu_x)$. Let $x^0,x^1,\dots$ be any run of BOLD (Figure 1) on these observations, started from an initial vector $\theta^0$ with all $\theta^0_x>0$, and write $N^n_x$ for the sample counts. Then
--
--   $$
--   \mathbb P\big(N^n_{x^*}=1\ \text{for all sufficiently large } n\big)\ \ge\ e^{-\mu_{x^*}}\prod_{y\ne x^*}\big(1-e^{-\mu_y}\big).
--   $$
--
--   Theorem 1 of the paper (p. 3374) asserts that under BOLD every alternative is sampled infinitely often, and all later results depend on it. For the Poisson family this fails in the strongest possible way. With the explicit positive probability above, the best alternative is sampled once, observes $0$, and is never sampled again. In particular its sample mean equals $0$ from then on, and it is never selected.
--
--   **Formalization Note** The observations are an `ObsArray` with laws `Fam x (μ x)`, and `X · ω` is a BOLD run for every $\omega$, with arbitrary tie-breaking. The family is $\theta\mapsto\mathrm{Poisson}(\theta)$ pushed forward to $\mathbb R$, with a Dirac mass at $\theta\le0$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, BOLD Figure 1 and conditions (10)-(13), pp. 3371-3372; Section 4: Theorem 1 (consistency, N^n_x -> infinity for all x), p. 3374; Poisson family

import Theorems.hex_8d.hex_31.Thm_BOLDSelect_Balance_rateI_poisson
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem bold_poisson_best_sampled_exactly_once_probability_lower_bound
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
      P {ω | ∀ᶠ n in atTop, sampleCount (fun m => X m ω) n xstar = 1} := by sorry

end BOLDSelect.Balance
