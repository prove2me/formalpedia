-- Prove2me | Theorems.hex_55.hex_68.Thm_BOLDSelect_Balance_bold_poisson_best_never_selected_with_positive_probability
-- name    : BOLDSelect.Balance.bold_poisson_best_never_selected_with_positive_probability
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T19:53:07.835738+00:00
-- url     : https://prove2.me/theorems/55683661-f156-55ce-a081-00317cf974c4
-- title:
--   Poisson BOLD: with positive probability the best alternative is sampled at most once and never selected afterwards
-- statement:
--   For Poisson outputs, with positive probability BOLD samples the best alternative at most once and, from the moment it has been sampled, never ranks it first.
--
--   Let there be $M>2$ alternatives with Poisson outputs of distinct positive means $\mu_x>0$ and a unique best alternative $x^*$. Let $\{W^k_x\}$ be independent observations with $W^k_x\sim\mathrm{Poisson}(\mu_x)$. Let $x^0,x^1,\dots$ be any run of BOLD (Figure 1) on these observations, started from an initial vector $\theta^0$ with all $\theta^0_x>0$. Write $N^n_x$ for the sample counts and $\theta^n_x$ for the sample means. Then
--
--   $$
--   \mathbb P\Big(\text{for all } n:\ N^n_{x^*}\le1\ \text{ and }\ \big(N^n_{x^*}>0\ \Rightarrow\ x^*\notin\arg\max_x\theta^n_x\big)\Big)>0 .
--   $$
--
--   Correct selection at time $n$ means $x^{*,n}=x^*$, where $x^{*,n}$ is chosen from $\arg\max_x\theta^n_x$ (p. 3369). On this event, therefore, correct selection never occurs once the best alternative has been sampled. The large-deviations analysis of the paper presumes that every alternative is sampled infinitely often and that the probability of incorrect selection decays exponentially. For Poisson outputs, a single zero observation of the best alternative can stall both.
--
--   **Formalization Note** The observations are an `ObsArray` with laws `Fam x (μ x)`, and `X · ω` is a BOLD run for every $\omega$, with arbitrary tie-breaking. The family is $\theta\mapsto\mathrm{Poisson}(\theta)$ pushed forward to $\mathbb R$, with a Dirac mass at $\theta\le0$. The hypotheses that the means are distinct and that $x^*$ is the unique best are part of the paper's setting; the proof does not use them.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 2: correct selection x^{*,n} = x^*, p. 3369; BOLD Figure 1, p. 3372; Section 4: Theorem 1, p. 3374; Poisson family

import Theorems.hex_8d.hex_31.Thm_BOLDSelect_Balance_rateI_poisson
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem bold_poisson_best_never_selected_with_positive_probability
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (μ : Fin M → ℝ) (hμ : Function.Injective μ) (hμpos : ∀ x, 0 < μ x)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (hθ0 : ∀ x, 0 < θ0 x) (X : ℕ → Ω → Fin M)
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    0 < P {ω | ∀ n, sampleCount (fun m => X m ω) n xstar ≤ 1 ∧
      (0 < sampleCount (fun m => X m ω) n xstar →
        xstar ∉ argmaxSet (sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n))} := by sorry

end BOLDSelect.Balance
