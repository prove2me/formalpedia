-- Prove2me | Theorems.hex_75.hex_76.Thm_BOLDSelect_Balance_bold_consistency_of_regular
-- name    : BOLDSelect.Balance.bold_consistency_of_regular
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T00:31:03.123201+00:00
-- url     : https://prove2.me/theorems/7576f0fd-a96e-5bea-bce0-83f8312ecfe0
-- title:
--   Theorem 1 (consistency of BOLD) under local non-degeneracy of $D_x$
-- statement:
--   Let Assumptions 1–3 hold, let the observations $W^k_x$ be independent with laws $F_x$ of mean $\mu_x$ (distinct means, interior to $H_x$), and let $(x^n)$ be any run of BOLD (Figure 1). Assume in addition local non-degeneracy of the rate functions: for every alternative $x$ and every $q\in\Theta_x$ there are $\rho,\kappa>0$ and $L$ such that
--   $$
--   \kappa\,|v-\theta|\le|D_x(v;\theta)|\le L\,|v-\theta|\qquad(|\theta-q|<\rho,\ |v-q|<\rho),
--   $$
--   where $D_x(u;\theta)=\partial_u I_x(u;\theta)$.
--
--   Then, almost surely, every alternative is sampled infinitely often:
--   $$
--   N^n_x\to\infty\qquad\text{for all }x .
--   $$
--
--   This is Theorem 1 of the paper under the added hypothesis, which closes the one configuration that Assumptions 1–3 alone do not obviously exclude (a single infinitely sampled alternative whose true mean equals a frozen sample mean). The hypothesis holds for normal, Bernoulli and other regular exponential families.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §4, Theorem 1, p. 3373; the local non-degeneracy hypothesis is added (not in the source).

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace BOLDSelect.Balance

theorem bold_consistency_of_regular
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
    ∀ᵐ ω ∂P, ∀ x : Fin M,
      Tendsto (fun n => sampleCount (fun m => X m ω) n x) atTop atTop := by sorry

end BOLDSelect.Balance
