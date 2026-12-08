-- Prove2me | Theorems.hex_b7.hex_80.Thm_BOLDSelect_Balance_bold_poisson_freeze_probability_lower_bound
-- name    : BOLDSelect.Balance.bold_poisson_freeze_probability_lower_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T19:54:55.371596+00:00
-- url     : https://prove2.me/theorems/b7805779-a9e9-540e-a8b7-008a918a12fe
-- title:
--   Poisson BOLD freezes a given alternative with probability at least $e^{-\mu_z}\prod_{y\ne z}(1-e^{-\mu_y})$
-- statement:
--   This is an explicit lower bound on the probability that Poisson BOLD samples a given alternative at most once.
--
--   Let there be $M>2$ alternatives with Poisson outputs of positive means $\mu_x>0$, and let $\{W^k_x\}$ be independent observations with $W^k_x\sim\mathrm{Poisson}(\mu_x)$. Let $x^0,x^1,\dots$ be any run of BOLD (Figure 1) on these observations, started from an initial vector $\theta^0$ with all $\theta^0_x>0$, and let $N^n_z$ be the number of samples of $z$ among the first $n$ stages. Then for every alternative $z$,
--
--   $$
--   \mathbb P\big(N^n_z\le 1\ \text{ for all } n\big)\ \ge\ e^{-\mu_z}\prod_{y\neq z}\big(1-e^{-\mu_y}\big).
--   $$
--
--   The right-hand side is the probability that the first observation of $z$ is $0$ and the first observation of every other alternative is positive. It is bounded away from $0$ uniformly in the run, so it quantifies how far Theorem 1 of the paper fails for Poisson outputs. For example, with $M=3$ and all means equal to $1$, BOLD gets stuck on any prescribed alternative with probability at least $e^{-1}(1-e^{-1})^2\approx0.147$.
--
--   **Formalization Note** The observations are an `ObsArray` with laws `Fam x (μ x)`, and `X · ω` is a BOLD run for every $\omega$, with arbitrary tie-breaking. The family is $\theta\mapsto\mathrm{Poisson}(\theta)$ pushed forward to $\mathbb R$, with a Dirac mass at $\theta\le0$. The bound is stated with `ENNReal.ofReal`.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 4: Theorem 1 (consistency), p. 3374; BOLD Figure 1, p. 3372; Poisson family

import Theorems.hex_8d.hex_31.Thm_BOLDSelect_Balance_rateI_poisson
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem bold_poisson_freeze_probability_lower_bound
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (μ : Fin M → ℝ) (hμpos : ∀ x, 0 < μ x)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (hθ0 : ∀ x, 0 < θ0 x) (X : ℕ → Ω → Fin M)
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) (z : Fin M) :
    ENNReal.ofReal (Real.exp (-μ z) * ∏ y ∈ Finset.univ.erase z, (1 - Real.exp (-μ y))) ≤
      P {ω | ∀ n, sampleCount (fun m => X m ω) n z ≤ 1} := by sorry

end BOLDSelect.Balance
