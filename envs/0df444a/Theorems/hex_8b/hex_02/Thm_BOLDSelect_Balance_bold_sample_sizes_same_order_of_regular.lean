-- Prove2me | Theorems.hex_8b.hex_02.Thm_BOLDSelect_Balance_bold_sample_sizes_same_order_of_regular
-- name    : BOLDSelect.Balance.bold_sample_sizes_same_order_of_regular
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T00:31:02.559004+00:00
-- url     : https://prove2.me/theorems/8b0249ae-e822-5146-8285-af70175a2ac7
-- title:
--   Theorem 2 (sample sizes of the same order) under local non-degeneracy of $D_x$
-- statement:
--   Let Assumptions 1–3 hold, let the observations $W^k_x$ be independent with laws $F_x$ of mean $\mu_x$ (distinct means, interior to $H_x$), and let $(x^n)$ be any run of BOLD (Figure 1). Assume in addition local non-degeneracy of the rate functions: for every alternative $x$ and every $q\in\Theta_x$ there are $\rho,\kappa>0$ and $L$ such that
--   $$
--   \kappa\,|v-\theta|\le|D_x(v;\theta)|\le L\,|v-\theta|\qquad(|\theta-q|<\rho,\ |v-q|<\rho),
--   $$
--   where $D_x(u;\theta)=\partial_u I_x(u;\theta)$.
--
--   Then, almost surely, all sample sizes are of the same order: for any two alternatives $x$ and $y$,
--   $$
--   \limsup_{n\to\infty}\frac{N^n_x}{N^n_y}<\infty .
--   $$
--
--   This is Theorem 2 of the paper under the added hypothesis used to complete the proof of Theorem 1.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §4, Theorem 2, p. 3374; the local non-degeneracy hypothesis is added (not in the source).

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace BOLDSelect.Balance

theorem bold_sample_sizes_same_order_of_regular
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ) (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ))
    (μ : Fin M → ℝ) (hμ : Function.Injective μ)
    (a b : Fin M → ℝ) (hH : ∀ x, a x < b x ∧ μ x ∈ Set.Ioo (a x) (b x))
    (Θ : Fin M → Set ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA1 : Assumption1 Fam a b) (hA2 : Assumption2 Fam a b) (hA3 : Assumption3 Fam)
    (hReg : ∀ x, ∀ q ∈ Θ x, ∃ ρ > 0, ∃ κ > 0, ∃ L : ℝ, ∀ θ v : ℝ, |θ - q| < ρ → |v - q| < ρ →
      κ * |v - θ| ≤ |rateD Fam x v θ| ∧ |rateD Fam x v θ| ≤ L * |v - θ|)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (hθ0 : ∀ x, θ0 x ∈ Θ x) (X : ℕ → Ω → Fin M)
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    ∀ᵐ ω ∂P, ∀ x y : Fin M,
      limsup (fun n =>
        (sampleCount (fun m => X m ω) n x : ℝ≥0∞) /
          (sampleCount (fun m => X m ω) n y : ℝ≥0∞)) atTop < ⊤ := by sorry

end BOLDSelect.Balance
