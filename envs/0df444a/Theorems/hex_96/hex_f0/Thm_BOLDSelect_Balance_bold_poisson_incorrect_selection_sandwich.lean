-- Prove2me | Theorems.hex_96.hex_f0.Thm_BOLDSelect_Balance_bold_poisson_incorrect_selection_sandwich
-- name    : BOLDSelect.Balance.bold_poisson_incorrect_selection_sandwich
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T21:27:57.477973+00:00
-- url     : https://prove2.me/theorems/96f00864-756c-555d-8b90-632c6a64d4dd
-- title:
--   Poisson BOLD: $L \le \liminf \mathrm{PICS} \le \limsup \mathrm{PICS} \le \mathbb P(\text{consistency fails})$
-- statement:
--   For Poisson outputs, the probability of incorrect selection of BOLD is asymptotically sandwiched between an explicit positive constant and the probability that consistency fails.
--
--   Let there be $M>2$ alternatives whose outputs are Poisson with distinct positive means $\mu_x>0$, and let $x^*$ be the unique best alternative. Let $\{W^k_x\}$ be independent observations with $W^k_x\sim\mathrm{Poisson}(\mu_x)$. Let $x^0,x^1,\dots$ be any measurable run of BOLD (Figure 1) on these observations, started from $\theta^0$ with all $\theta^0_x>0$. Write $\mathrm{PICS}_n=\mathbb P(x^*\notin\arg\max_x\theta^n_x)$ for the probability of incorrect selection (p. 3369), and set
--   $$
--   L=e^{-\mu_{x^*}}\prod_{y\ne x^*}\big(1-e^{-\mu_y}\big).
--   $$
--   Then
--   $$
--   L\ \le\ \liminf_{n\to\infty}\mathrm{PICS}_n\ \le\ \limsup_{n\to\infty}\mathrm{PICS}_n\ \le\ \mathbb P\big(\exists x:\ N^n_x\not\to\infty\big).
--   $$
--
--   In particular, for Poisson BOLD the consistency of Theorem 1 (p. 3374) fails with probability at least $L>0$. The persistent probability of incorrect selection is controlled from above by exactly this failure.
--
--   **Formalization Note** The family is $\theta\mapsto\mathrm{Poisson}(\theta)$ pushed forward to $\mathbb R$, with a Dirac mass at $\theta\le0$. Probabilities, liminf and limsup are taken in $[0,\infty]$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 2: probability of incorrect selection and correct selection x^{*,n} = x^*, p. 3369; problem (2), p. 3370; BOLD Figure 1 and condition (12), p. 3372; Section 4: discussion of convergence rates, p. 3373, and Theorem 1 (consistency), p. 3374; Poisson family

import Theorems.hex_8d.hex_31.Thm_BOLDSelect_Balance_rateI_poisson
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem bold_poisson_incorrect_selection_sandwich
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (μ : Fin M → ℝ) (hμ : Function.Injective μ) (hμpos : ∀ x, 0 < μ x)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (hθ0 : ∀ x, 0 < θ0 x) (X : ℕ → Ω → Fin M) (hXm : ∀ n, Measurable (X n))
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    ENNReal.ofReal (Real.exp (-μ xstar) * ∏ y ∈ Finset.univ.erase xstar, (1 - Real.exp (-μ y))) ≤
      liminf (fun n => P {ω | xstar ∉
        argmaxSet (sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n)}) atTop ∧
    liminf (fun n => P {ω | xstar ∉
        argmaxSet (sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n)}) atTop ≤
      limsup (fun n => P {ω | xstar ∉
        argmaxSet (sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n)}) atTop ∧
    limsup (fun n => P {ω | xstar ∉
        argmaxSet (sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n)}) atTop ≤
      P {ω | ¬ ∀ x : Fin M, Tendsto (fun n => sampleCount (fun m => X m ω) n x) atTop atTop} := by sorry

end BOLDSelect.Balance
