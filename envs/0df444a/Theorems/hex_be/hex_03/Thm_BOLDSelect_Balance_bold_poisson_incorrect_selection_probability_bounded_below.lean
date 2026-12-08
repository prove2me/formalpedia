-- Prove2me | Theorems.hex_be.hex_03.Thm_BOLDSelect_Balance_bold_poisson_incorrect_selection_probability_bounded_below
-- name    : BOLDSelect.Balance.bold_poisson_incorrect_selection_probability_bounded_below
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T20:31:15.637489+00:00
-- url     : https://prove2.me/theorems/be03c9ae-2e3a-5e59-801b-35bfc620fdf4
-- title:
--   Poisson BOLD: the probability of incorrect selection is bounded away from zero
-- statement:
--   For Poisson outputs, the probability of incorrect selection of BOLD does not tend to zero.
--
--   Let there be $M>2$ alternatives whose outputs are Poisson with distinct positive means $\mu_x>0$, and let $x^*$ be the unique best alternative. Let $\{W^k_x\}$ be independent observations with $W^k_x\sim\mathrm{Poisson}(\mu_x)$. Let $x^0,x^1,\dots$ be any run of BOLD (Figure 1) on these observations, started from an initial vector $\theta^0$ with all $\theta^0_x>0$, and write $\theta^n_x$ for the sample means. Then there is a constant $c>0$ such that, for all sufficiently large $n$,
--
--   $$
--   \mathbb P\big(x^*\notin\arg\max_x\theta^n_x\big)\ \ge\ c .
--   $$
--
--   The paper's objective is to make the probability of incorrect selection $\mathbb P(x^{*,n}\ne x^*)$ small. Its analysis rests on the consistency result of Theorem 1 (p. 3374): $N^n_x\to\infty$ for every $x$. Section 4 already cautions that an adaptive allocation converging to the optimal static one need not attain an exponential rate. For the Poisson family the situation is worse: the probability of incorrect selection does not even tend to $0$. The selected alternative $x^{*,n}$ is an element of $\arg\max_x\theta^n_x$, so the event in the display is contained in $\{x^{*,n}\ne x^*\}$.
--
--   **Formalization Note** The observations are an `ObsArray` with laws `Fam x (μ x)`, and `X · ω` is a BOLD run for every $\omega$, with arbitrary tie-breaking. The family is $\theta\mapsto\mathrm{Poisson}(\theta)$ pushed forward to $\mathbb R$, with a Dirac mass at $\theta\le0$. The probability bound is stated in $[0,\infty]$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 2: probability of incorrect selection and correct selection x^{*,n} = x^*, p. 3369; problem (2), p. 3370; BOLD Figure 1 and condition (12), p. 3372; Section 4: discussion of convergence rates, p. 3373, and Theorem 1 (consistency), p. 3374; Poisson family

import Theorems.hex_8d.hex_31.Thm_BOLDSelect_Balance_rateI_poisson
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem bold_poisson_incorrect_selection_probability_bounded_below
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (μ : Fin M → ℝ) (hμ : Function.Injective μ) (hμpos : ∀ x, 0 < μ x)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (hθ0 : ∀ x, 0 < θ0 x) (X : ℕ → Ω → Fin M)
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    ∃ c : ℝ≥0∞, 0 < c ∧ ∀ᶠ n in atTop,
      c ≤ P {ω | xstar ∉ argmaxSet (sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n)} := by sorry

end BOLDSelect.Balance
