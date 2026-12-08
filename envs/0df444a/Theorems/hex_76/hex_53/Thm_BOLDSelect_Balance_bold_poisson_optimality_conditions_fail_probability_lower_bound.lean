-- Prove2me | Theorems.hex_76.hex_53.Thm_BOLDSelect_Balance_bold_poisson_optimality_conditions_fail_probability_lower_bound
-- name    : BOLDSelect.Balance.bold_poisson_optimality_conditions_fail_probability_lower_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T21:18:20.444698+00:00
-- url     : https://prove2.me/theorems/765302d5-7f51-5aa3-9ba8-c591d9261a8e
-- title:
--   Poisson BOLD: the optimality conditions fail with probability at least $\sum_{z\ne x^*}e^{-\mu_z}\prod_{y\ne z}(1-e^{-\mu_y})$
-- statement:
--   For Poisson outputs, the optimality conditions that BOLD is claimed to learn fail with an explicit positive probability.
--
--   Let there be $M>2$ alternatives with Poisson outputs of distinct positive means $\mu_x>0$ and a unique best alternative $x^*$. Let $\{W^k_x\}$ be independent observations with $W^k_x\sim\mathrm{Poisson}(\mu_x)$. Let $x^0,x^1,\dots$ be any run of BOLD (Figure 1) on these observations, started from an initial vector $\theta^0$ with all $\theta^0_x>0$. Let $\Delta^n$ be the balance sum (12) at $x^*$, and $\Gamma^n_{x^*,x}$ the empirical rates (11), both evaluated at the time-$n$ state $(N^n,\theta^n)$. Then
--
--   $$
--   \mathbb P\Big(\neg\Big[\Delta^n\to1\ \text{ and }\ \frac{\Gamma^n_{x^*,y}}{\Gamma^n_{x^*,z}}\to1\ \text{ for all } y,z\neq x^*\Big]\Big)\ \ge\ \sum_{z\ne x^*}e^{-\mu_z}\prod_{y\ne z}\big(1-e^{-\mu_y}\big).
--   $$
--
--   The bracket is the conclusion of the paper's main result: BOLD learns the solution of (5)–(6) with probability 1 (Section 4, p. 3373; Theorems 3 and 4, pp. 3374–3375). For Poisson outputs it fails at least on the disjoint events $E_z$, $z\ne x^*$, on which the first observation of $z$ is $0$ and every other first observation is positive. Each $E_z$ has probability $e^{-\mu_z}\prod_{y\ne z}(1-e^{-\mu_y})$. For example, with means $1,\tfrac12,\tfrac14$ the bound is about $0.28$.
--
--   **Formalization Note** The family is $\theta\mapsto\mathrm{Poisson}(\theta)$ pushed forward to $\mathbb R$, with a Dirac mass at $\theta\le0$. Rates are `ℝ≥0∞`-valued, so $0/0=\infty/\infty=0$. No measurability of the decisions is assumed.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 4: Theorem 4 and the concluding claim that BOLD asymptotically learns the solution of the optimality conditions (5)-(6), pp. 3374-3375; balance sum (12) and rates (11), p. 3372; Poisson family

import Theorems.hex_8d.hex_31.Thm_BOLDSelect_Balance_rateI_poisson
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem bold_poisson_optimality_conditions_fail_probability_lower_bound
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (μ : Fin M → ℝ) (hμ : Function.Injective μ) (hμpos : ∀ x, 0 < μ x)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (hθ0 : ∀ x, 0 < θ0 x) (X : ℕ → Ω → Fin M)
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    ENNReal.ofReal (∑ z ∈ Finset.univ.erase xstar,
        Real.exp (-μ z) * ∏ y ∈ Finset.univ.erase z, (1 - Real.exp (-μ y))) ≤
      P {ω | ¬ (Tendsto (fun n => balanceSum Fam
        (sampleCount (fun m => X m ω) n)
        (sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n) xstar) atTop (𝓝 1) ∧
      ∀ y z : Fin M, y ≠ xstar → z ≠ xstar →
        Tendsto (fun n =>
        gammaRate Fam (sampleCount (fun m => X m ω) n)
          (sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n) xstar y /
        gammaRate Fam (sampleCount (fun m => X m ω) n)
          (sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n) xstar z) atTop (𝓝 1))} := by sorry

end BOLDSelect.Balance
