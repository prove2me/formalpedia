-- Prove2me | Theorems.hex_d2.hex_45.Thm_BOLDSelect_Balance_bold_poisson_misses_allocation_with_positive_probability
-- name    : BOLDSelect.Balance.bold_poisson_misses_allocation_with_positive_probability
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T19:39:17.930526+00:00
-- url     : https://prove2.me/theorems/d2455ba9-2e06-54d5-8e9e-b7c4a7367b53
-- title:
--   Poisson BOLD misses every positive allocation (in particular the optimal one) with positive probability
-- statement:
--   For Poisson outputs, BOLD fails with positive probability to learn any allocation with all components positive. In particular, with positive probability it does not learn the optimal static allocation.
--
--   Let there be $M>2$ alternatives with Poisson outputs of means $\mu_x>0$, and let $\{W^k_x\}$ be independent observations with $W^k_x\sim\mathrm{Poisson}(\mu_x)$. Let $x^0,x^1,\dots$ be any run of BOLD (Figure 1) on these observations, started from an initial vector with all $\theta^0_x>0$. Then for every vector $\alpha$ with $\alpha_x>0$ for all $x$,
--
--   $$
--   \mathbb P\Big(\text{not } \frac{N^n_x}{n}\to\alpha_x\ \text{for every }x\Big)>0 .
--   $$
--
--   The optimal static allocation of Glynn and Juneja, which solves (5)–(6), has all components positive. The paper's conclusion is that BOLD learns the solution of the optimality conditions (5)–(6) (Theorems 3–4, p. 3375). By this theorem, that conclusion cannot hold almost surely for Poisson outputs, even though they satisfy Assumptions 1–4. The reason is the positive-probability event on which some alternative is sampled at most once (`bold_poisson_inconsistent_with_positive_probability`); there its sampling proportion tends to $0$.
--
--   **Formalization Note** The observations are an `ObsArray` with laws `Fam x (μ x)`, and `X · ω` is a BOLD run for every $\omega$. The family is $\theta\mapsto\mathrm{Poisson}(\theta)$ pushed forward to $\mathbb R$, with a Dirac mass at $\theta\le0$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 4: Theorems 1, 3 and 4 and the concluding claim that BOLD learns the solution of the optimality conditions (5)-(6), pp. 3374-3375; Poisson family

import Theorems.hex_8d.hex_31.Thm_BOLDSelect_Balance_rateI_poisson
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem bold_poisson_misses_allocation_with_positive_probability
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (μ : Fin M → ℝ) (hμpos : ∀ x, 0 < μ x)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (hθ0 : ∀ x, 0 < θ0 x) (X : ℕ → Ω → Fin M)
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω))
    (α : Fin M → ℝ) (hα : ∀ x, 0 < α x) :
    0 < P {ω | ¬ ∀ x : Fin M, Tendsto (fun n : ℕ => (sampleCount (fun m => X m ω) n x : ℝ) / n)
      atTop (𝓝 (α x))} := by sorry

end BOLDSelect.Balance
