-- Prove2me | Theorems.hex_c0.hex_96.Thm_PersuasionStopping_theorem_3_primal
-- name    : PersuasionStopping.theorem_3_primal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T02:20:50.699252+00:00
-- url     : https://prove2.me/theorems/c096b6d8-43bc-59b6-a07c-9ae7b02380de
-- title:
--   Theorem 3 (time-risk loving), primal form: optimal policies keep obedience binding up to $\bar t$
-- statement:
--   Consider the finite-state persuasion model $(\Theta,\bar T,\mu_0,U,V)$ with $T=[0,\bar T]$, under the standing assumptions and Assumption 2 (continuity): $U$ is continuous on $\Delta(\Theta)\times T$, $V$ is upper semicontinuous, and $\{V(\mu,\cdot)\}_\mu$ is equicontinuous. Suppose $U$ and $V$ are twice differentiable in $t$ on $T$ and that one of the following holds for all $(\mu,t)\in\Delta(\Theta)\times T$:
--
--   1. $V''_t(\mu,t)>0$ and $U''_t(\mu,t)\ge 0$;
--   2. $V'_t(\mu,t)>0$, $V''_t(\mu,t)\ge 0$ and $U''_t(\mu,t)>0$.
--
--   Let $f$ solve the relaxed problem (R), and let $\bar t=\sup\{t:(\mu,t)\in\operatorname{supp} f\}$. If $\bar t<\bar T$, then the conditional obedience constraint binds on $[0,\bar t]$:
--   $$
--   G(f)(t)=\int_{\tau>t}U(\mu,\tau)\,f(d\mu,d\tau)-U\Big(\int_{\tau>t}\mu\,f(d\mu,d\tau),\,t\Big)=0\qquad\text{for all }t\in[0,\bar t].
--   $$
--
--   This is the conclusion of Theorem 3 of the source. The source states it for a pair $(f,\Lambda)$ solving the Lagrangian problem (D); since a primal solution of (D) solves (R), the present form implies it. When the sender is time-risk loving, any slack in the agent's obedience could be exploited by spreading stopping times further, so at an optimum the agent never strictly prefers to continue before the last stopping time.
--
--   **Formalization Note.** Second derivatives are one-sided within $T$ (`HasDerivWithinAt`). The homogeneous extension of $U$ is used for unnormalized beliefs.
-- source:
--   Koh, Sanguanmoo & Zhong, Persuasion and Optimal Stopping, arXiv:2406.12278v4, https://arxiv.org/abs/2406.12278v4, Theorem 3 (p. 15), proof in Appendix C.3 (pp. 38-39); this is the primal form of the same conclusion

import Mathlib
import Definitions.hex_ab.hex_db.Def_PersuasionStopping_TimeRisk

open MeasureTheory Set Filter Topology Real
open scoped ENNReal

namespace PersuasionStopping

/-- Primal form of Theorem 3: under time-risk loving preferences, every solution `f` of (R)
with `t̄ < Tbar` makes (OC-C) bind on `[0, t̄]`. -/
theorem theorem_3_primal {Θ : Type} [Fintype Θ] [DecidableEq Θ] (M : Model Θ) (hM : M.Standing)
    (h2 : M.Assumption2) (U1 U2 V1 V2 : (Θ → ℝ) → ℝ → ℝ)
    (hU : ∀ μ ∈ stdSimplex ℝ Θ, ∀ t ∈ M.T,
      HasDerivWithinAt (M.U μ) (U1 μ t) M.T t ∧ HasDerivWithinAt (U1 μ) (U2 μ t) M.T t)
    (hV : ∀ μ ∈ stdSimplex ℝ Θ, ∀ t ∈ M.T,
      HasDerivWithinAt (M.V μ) (V1 μ t) M.T t ∧ HasDerivWithinAt (V1 μ) (V2 μ t) M.T t)
    (hcurv : (∀ μ ∈ stdSimplex ℝ Θ, ∀ t ∈ M.T, 0 < V2 μ t ∧ 0 ≤ U2 μ t) ∨
      (∀ μ ∈ stdSimplex ℝ Θ, ∀ t ∈ M.T, 0 < V1 μ t ∧ 0 ≤ V2 μ t ∧ 0 < U2 μ t))
    (f : Measure ((Θ → ℝ) × ℝ)) (hf : M.SolvesR f)
    (htbar : Model.supTime f < M.Tbar) :
    ∀ t, 0 ≤ t → t ≤ Model.supTime f → M.slack f t = 0 := by sorry

end PersuasionStopping
