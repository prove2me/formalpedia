-- Prove2me | Theorems.hex_91.hex_fc.Thm_BOLDSelect_Balance_bold_learns_optimality_conditions_of_curvature
-- name    : BOLDSelect.Balance.bold_learns_optimality_conditions_of_curvature
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T02:44:22.05197+00:00
-- url     : https://prove2.me/theorems/91fcdc76-2c60-541c-8f8a-de951a031907
-- title:
--   BOLD learns the optimality conditions (Theorems 3 and 4) under a curvature condition
-- statement:
--   This is a corrected form of the mission's main result (Theorems 3 and 4 of the source), in which Assumption 4 is replaced by a curvature condition on the rate functions.
--
--   Let Assumptions 1–3 and the standing parameter-space convention hold. Let the observations $W^k_x$ be independent with laws $F_x$ of distinct means $\mu_x$, interior to $H_x$, and let $x^*$ be the best alternative. Let $(x^n)$ be any run of BOLD (Figure 1). Assume in addition the **curvature condition**: for every alternative $x$ there is a function $D_x'$ such that
--
--   1. at every point $(u,\theta)$ of the effective domain, $v\mapsto D_x(v;\theta)$ is differentiable at $u$ with derivative $D_x'(u;\theta)=\partial_u^2I_x(u;\theta)>0$;
--   2. $(u,\theta)\mapsto D_x'(u;\theta)$ is continuous at every diagonal point $(q,q)$ with $q\in\Theta_x$.
--
--   Then, almost surely, BOLD satisfies both optimality conditions asymptotically:
--
--   $$
--   \sum_{x\neq x^*}\frac{I^n_{x^*}(u^n_{x^*,x})}{I^n_x(u^n_{x^*,x})}\longrightarrow1,\qquad\frac{\Gamma^n_{x^*,y}}{\Gamma^n_{x^*,z}}\longrightarrow1\quad(y,z\neq x^*).
--   $$
--
--   The curvature condition is a smoothness hypothesis like Assumption 4 (p. 3374), which asks for continuous differentiability of the rate functions in $\theta$. It holds for the normal family and, at the diagonal, $D_x'(\theta;\theta)=1/\operatorname{Var}F_x(\theta)$ for every family with a finite moment generating function near $0$. It rules out rate functions that are affine on an interval, for which (10) may have a continuum of solutions, and rate functions vanishing to infinite order on the diagonal.
--
--   **Formalization Note** The curvature condition is the hypothesis `hC`; it implies the hypotheses `hReg` (local non-degeneracy) and `hS` (strict convexity) of `bold_learns_optimality_conditions_of_regular_strict`.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §4, Theorems 3 and 4 and Assumptions 1-4, pp. 3373-3375. The curvature condition replaces Assumption 4 (an added hypothesis, not in the source).

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace BOLDSelect.Balance

theorem bold_learns_optimality_conditions_of_curvature
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ) (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ))
    (μ : Fin M → ℝ) (hμ : Function.Injective μ)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (a b : Fin M → ℝ) (hH : ∀ x, a x < b x ∧ μ x ∈ Set.Ioo (a x) (b x))
    (Θ : Fin M → Set ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA1 : Assumption1 Fam a b) (hA2 : Assumption2 Fam a b) (hA3 : Assumption3 Fam)
    (hC : ∀ x, ∃ D2 : ℝ → ℝ → ℝ,
      (∀ θ u, (u, θ) ∈ effDom Fam x →
        HasDerivAt (fun v => rateD Fam x v θ) (D2 u θ) u ∧ 0 < D2 u θ) ∧
      ∀ q ∈ Θ x, ContinuousAt (fun p : ℝ × ℝ => D2 p.1 p.2) (q, q))
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (hθ0 : ∀ x, θ0 x ∈ Θ x) (X : ℕ → Ω → Fin M)
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n => balanceSum Fam
        (sampleCount (fun m => X m ω) n)
        (sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n) xstar) atTop (𝓝 1) ∧
      ∀ y z : Fin M, y ≠ xstar → z ≠ xstar →
        Tendsto (fun n =>
        gammaRate Fam (sampleCount (fun m => X m ω) n)
          (sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n) xstar y /
        gammaRate Fam (sampleCount (fun m => X m ω) n)
          (sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n) xstar z) atTop (𝓝 1) := by sorry

end BOLDSelect.Balance
