-- Prove2me | Theorems.hex_7f.hex_74.Thm_BOLDSelect_Balance_bold_total_balance_of_regular_strict
-- name    : BOLDSelect.Balance.bold_total_balance_of_regular_strict
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T00:58:15.970454+00:00
-- url     : https://prove2.me/theorems/7f7419b4-782c-5c12-b519-ccc18c952fa0
-- title:
--   Theorem 3 (total balance) for strictly convex, non-degenerate rate functions
-- statement:
--   This is Theorem 3 of the paper (total balance) under two added regularity hypotheses on the rate functions.
--
--   Let Assumptions 1–3 hold. Let the observations $W^k_x$ be independent with laws $F_x$ of mean $\mu_x$, where the means are distinct, interior to $H_x$, and $x^*$ is the best alternative. Let $(x^n)$ be any run of BOLD (Figure 1). Assume in addition:
--
--   1. **local non-degeneracy:** for every alternative $x$ and every $q\in\Theta_x$ there are $\rho,\kappa>0$ and $L$ such that
--   $$
--   \kappa\,|v-\theta|\le|D_x(v;\theta)|\le L\,|v-\theta|\qquad(|\theta-q|<\rho,\ |v-q|<\rho);
--   $$
--   2. **strict convexity:** for every $z$ and $q\in\Theta_z$, $u\mapsto D_z(u;q)$ is strictly increasing on the effective domain.
--
--   Here $D_x(u;\theta)=\partial_u I_x(u;\theta)$. Strict convexity makes the solution $u^n_{x^*,x}$ of (10) unique, as asserted on p. 3371.
--
--   Then, almost surely,
--   $$
--   \sum_{x\neq x^*}\frac{I_{x^*}\!\left(u^n_{x^*,x};\theta^n_{x^*}\right)}{I_x\!\left(u^n_{x^*,x};\theta^n_x\right)}\;\longrightarrow\;1\qquad(n\to\infty),
--   $$
--   that is, BOLD asymptotically satisfies the total balance condition (5). Both hypotheses hold, for example, for normal and Bernoulli families. Without strict convexity, the solution of (10) need not be unique, and the formal Theorem 3 can fail (see the mission discussion). Assumption 4 is not needed.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §4, Theorem 3, p. 3374; uniqueness of the solution of (10) asserted p. 3371. Local non-degeneracy and strict convexity are added hypotheses (not in the source).

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace BOLDSelect.Balance

theorem bold_total_balance_of_regular_strict
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ) (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ))
    (μ : Fin M → ℝ) (hμ : Function.Injective μ)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (a b : Fin M → ℝ) (hH : ∀ x, a x < b x ∧ μ x ∈ Set.Ioo (a x) (b x))
    (Θ : Fin M → Set ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA1 : Assumption1 Fam a b) (hA2 : Assumption2 Fam a b) (hA3 : Assumption3 Fam)
    (hReg : ∀ x, ∀ q ∈ Θ x, ∃ ρ > 0, ∃ κ > 0, ∃ L : ℝ, ∀ θ v : ℝ, |θ - q| < ρ → |v - q| < ρ →
      κ * |v - θ| ≤ |rateD Fam x v θ| ∧ |rateD Fam x v θ| ≤ L * |v - θ|)
    (hS : ∀ z, ∀ q ∈ Θ z, ∀ u v, (u, q) ∈ effDom Fam z → (v, q) ∈ effDom Fam z → u < v →
      rateD Fam z u q < rateD Fam z v q)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (hθ0 : ∀ x, θ0 x ∈ Θ x) (X : ℕ → Ω → Fin M)
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n => balanceSum Fam
        (sampleCount (fun m => X m ω) n)
        (sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n) xstar) atTop (𝓝 1) := by sorry

end BOLDSelect.Balance
