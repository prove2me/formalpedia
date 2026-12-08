-- Prove2me | Theorems.hex_5b.hex_0a.Thm_BOLDSelect_Balance_bold_poisson_sample_sizes_not_same_order_with_positive_probability
-- name    : BOLDSelect.Balance.bold_poisson_sample_sizes_not_same_order_with_positive_probability
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T19:49:12.074481+00:00
-- url     : https://prove2.me/theorems/5b0a363d-8a44-553b-905c-a5be8c00ad6a
-- title:
--   Poisson BOLD violates Theorem 2 (same-order sample sizes) with positive probability
-- statement:
--   For Poisson outputs, the conclusion of Theorem 2 (all sample sizes grow at the same order) fails with positive probability.
--
--   Let there be $M>2$ alternatives with Poisson outputs of distinct positive means $\mu_x>0$, and let $\{W^k_x\}$ be independent observations with $W^k_x\sim\mathrm{Poisson}(\mu_x)$. Let $x^0,x^1,\dots$ be any run of BOLD (Figure 1) on these observations, started from an initial vector $\theta^0$ with all $\theta^0_x>0$, and let $N^n_x$ be the number of samples of $x$ among the first $n$ stages. Then
--
--   $$
--   \mathbb P\Big(\limsup_{n\to\infty}\frac{N^n_x}{N^n_y}=\infty\ \text{ for some } x,y\Big)>0 .
--   $$
--
--   Theorem 2 of the paper states that, almost surely, $\limsup_n N^n_x/N^n_y<\infty$ for every pair $x,y$ under Assumptions 1–3. Poisson outputs satisfy the analogues of these assumptions but are not covered by the parameter-space convention. This result shows that Theorem 2 genuinely fails for them. The reason is the same freeze that breaks Theorem 1: with positive probability some alternative is sampled at most once, while the total sample size grows without bound.
--
--   **Formalization Note** Ratios are computed in $[0,\infty]$, where $a/0=\infty$ for $a\neq0$ and $0/0=0$. The observations are an `ObsArray` with laws `Fam x (μ x)`, and `X · ω` is a BOLD run for every $\omega$, with arbitrary tie-breaking. The family is $\theta\mapsto\mathrm{Poisson}(\theta)$ pushed forward to $\mathbb R$, with a Dirac mass at $\theta\le0$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 4: Theorem 2 (sample sizes of the same order), p. 3374; BOLD Figure 1, p. 3372; Poisson family

import Theorems.hex_8d.hex_31.Thm_BOLDSelect_Balance_rateI_poisson
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem bold_poisson_sample_sizes_not_same_order_with_positive_probability
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (μ : Fin M → ℝ) (hμ : Function.Injective μ) (hμpos : ∀ x, 0 < μ x)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (hθ0 : ∀ x, 0 < θ0 x) (X : ℕ → Ω → Fin M)
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    0 < P {ω | ¬ ∀ x y : Fin M,
      limsup (fun n =>
        (sampleCount (fun m => X m ω) n x : ℝ≥0∞) /
          (sampleCount (fun m => X m ω) n y : ℝ≥0∞)) atTop < ⊤} := by sorry

end BOLDSelect.Balance
