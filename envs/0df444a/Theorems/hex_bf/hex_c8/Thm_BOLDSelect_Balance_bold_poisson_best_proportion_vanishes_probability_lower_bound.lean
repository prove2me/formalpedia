-- Prove2me | Theorems.hex_bf.hex_c8.Thm_BOLDSelect_Balance_bold_poisson_best_proportion_vanishes_probability_lower_bound
-- name    : BOLDSelect.Balance.bold_poisson_best_proportion_vanishes_probability_lower_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T20:44:01.415155+00:00
-- url     : https://prove2.me/theorems/bfc8e489-18a0-508c-ad7c-58ac3e6f289b
-- title:
--   Poisson BOLD: with probability at least $e^{-\mu_{x^*}}\prod_{y\ne x^*}(1-e^{-\mu_y})$ the best alternative's sampling proportion tends to $0$
-- statement:
--   For Poisson outputs, with probability at least $e^{-\mu_{x^*}}\prod_{y\ne x^*}(1-e^{-\mu_y})$, the proportion of the budget that BOLD allocates to the best alternative tends to $0$.
--
--   Let there be $M>2$ alternatives whose outputs are Poisson with distinct positive means $\mu_x>0$, and let $x^*$ be the unique best alternative. Let $\{W^k_x\}$ be independent observations with $W^k_x\sim\mathrm{Poisson}(\mu_x)$. Let $x^0,x^1,\dots$ be any run of BOLD (Figure 1) on these observations, started from an initial vector $\theta^0$ with all $\theta^0_x>0$, and write $N^n_x$ for the sample counts. Then
--
--   $$
--   \mathbb P\Big(\frac{N^n_{x^*}}{n}\longrightarrow0\Big)\ \ge\ e^{-\mu_{x^*}}\prod_{y\ne x^*}\big(1-e^{-\mu_y}\big).
--   $$
--
--   The paper presents BOLD as an algorithm that "provably learns" the optimal allocation $\alpha^*$ of problem (2) (abstract and Conclusion, p. 3377). It asserts that BOLD learns the solution of the optimality conditions (5)–(6) with probability 1 (Section 4, p. 3373), and every solution of these conditions has $\alpha_{x^*}>0$. For the Poisson family, the empirical allocation instead converges to a vector with $x^*$-component $0$ on an event of explicit positive probability, so it cannot converge to $\alpha^*$ there.
--
--   **Formalization Note** The observations are an `ObsArray` with laws `Fam x (μ x)`, and `X · ω` is a BOLD run for every $\omega$, with arbitrary tie-breaking. The family is $\theta\mapsto\mathrm{Poisson}(\theta)$ pushed forward to $\mathbb R$, with a Dirac mass at $\theta\le0$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, BOLD Figure 1 and conditions (10)-(13), pp. 3371-3372; problem (2) and optimality conditions (5)-(6), pp. 3369-3371; Section 4: claim that BOLD learns the solution of (5)-(6) w.p. 1, p. 3373; Conclusion, p. 3377; Poisson family

import Theorems.hex_8d.hex_31.Thm_BOLDSelect_Balance_rateI_poisson
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem bold_poisson_best_proportion_vanishes_probability_lower_bound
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
      P {ω | Tendsto (fun n : ℕ => (sampleCount (fun m => X m ω) n xstar : ℝ) / (n : ℝ)) atTop
        (𝓝 0)} := by sorry

end BOLDSelect.Balance
