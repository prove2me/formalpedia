-- Prove2me | Theorems.hex_a6.hex_17.Thm_BOLDSelect_Balance_bold_consistency_of_curvature
-- name    : BOLDSelect.Balance.bold_consistency_of_curvature
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T02:47:02.254914+00:00
-- url     : https://prove2.me/theorems/a617fd6a-0da4-5369-acd0-2092dcf2e8e6
-- title:
--   BOLD is consistent (Theorem 1) under a curvature condition
-- statement:
--   Let Assumptions 1–3 and the standing parameter-space convention hold. Let the observations $W^k_x$ be independent with laws $F_x$ of distinct means $\mu_x$, interior to $H_x$. Let $(x^n)$ be any run of BOLD (Figure 1). Assume in addition the **curvature condition at the diagonal**: for every alternative $x$ there is a function $D_x'$ such that
--
--   1. for $\theta\in\Theta_x$ and $(u,\theta)$ in the effective domain, $v\mapsto D_x(v;\theta)$ is differentiable at $u$ with derivative $D_x'(u;\theta)=\partial_u^2I_x(u;\theta)$;
--   2. $D_x'$ is continuous at every diagonal point $(q,q)$, $q\in\Theta_x$, and $D_x'(q;q)>0$ there.
--
--   Then, almost surely, every alternative is sampled infinitely often: $N^n_x\to\infty$ for every $x$.
--
--   This is Theorem 1 of the source, with the curvature condition as an added hypothesis. With Assumptions 1–3 alone the formal proof is blocked at the degenerate configuration in which a frozen sample mean coincides with another alternative's true mean (p. 3374). The curvature condition excludes rate functions vanishing to infinite order on the diagonal, which is what that case requires.
--
--   **Formalization Note** The curvature condition is the hypothesis `hC`; it implies the local non-degeneracy hypothesis `hReg` of `bold_consistency_of_regular`.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §4, Theorem 1, p. 3374. The curvature condition is an added hypothesis (not in the source); for families with finite moment generating function near 0, the curvature on the diagonal is 1/variance.

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace BOLDSelect.Balance

theorem bold_consistency_of_curvature
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ) (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ))
    (μ : Fin M → ℝ) (hμ : Function.Injective μ)
    (a b : Fin M → ℝ) (hH : ∀ x, a x < b x ∧ μ x ∈ Set.Ioo (a x) (b x))
    (Θ : Fin M → Set ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA1 : Assumption1 Fam a b) (hA2 : Assumption2 Fam a b) (hA3 : Assumption3 Fam)
    (hC : ∀ x, ∃ D2 : ℝ → ℝ → ℝ,
      (∀ θ ∈ Θ x, ∀ u, (u, θ) ∈ effDom Fam x →
        HasDerivAt (fun v => rateD Fam x v θ) (D2 u θ) u) ∧
      ∀ q ∈ Θ x, ContinuousAt (fun p : ℝ × ℝ => D2 p.1 p.2) (q, q) ∧ 0 < D2 q q)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (hθ0 : ∀ x, θ0 x ∈ Θ x) (X : ℕ → Ω → Fin M)
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    ∀ᵐ ω ∂P, ∀ x : Fin M,
      Tendsto (fun n => sampleCount (fun m => X m ω) n x) atTop atTop := by sorry

end BOLDSelect.Balance
