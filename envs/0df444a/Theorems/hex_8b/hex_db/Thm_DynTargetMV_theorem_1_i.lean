-- Prove2me | Theorems.hex_8b.hex_db.Thm_DynTargetMV_theorem_1_i
-- name    : DynTargetMV.theorem_1_i
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-10-31T02:44:24.535753+00:00
-- url     : https://prove2.me/theorems/8bdba501-7dd7-4783-a999-f702cc56720a
-- title:
--   Theorem 1 (i) — $\hat\pi(t,x)=xv^*(t)$ for the gross-return target (corrected: $\Pi$ is the time-$t$ self's set)
-- statement:
--   Let $r,b,\sigma,Q$ be a market satisfying Assumption 1, with end date $T$ and initial wealth $x_0>0$, and let $W$ be a standard $d$-dimensional Brownian motion on a filtered probability space. Let Assumptions 2, 3 and 4 hold, with $v^*$ the solution of (2.10). Let $L$ be the target (2.7). Then
--   $$
--   \hat\pi(t,x)=x\,v^*(t),\quad t\in[0,T),\ x\in\mathbb R, \tag{2.11}
--   $$
--   is an equilibrium strategy. Moreover, any equilibrium strategy $\hat\pi$ such that $\hat\pi(t,x)/x$ is independent of $x\in\mathbb R$ and right-continuous, square-integrable in $t\in[0,T)$ is given by (2.11).
--
--   Part (i) of the main result: the optimal fraction of wealth in the stocks is the solution of a static problem.
--
--   Differences from the source:
--   - correction: Π^π̂_{t,x} (p.8) asks that π_{t,ε,π} be feasible in the sense of p.7, with all constraints at all times along the path from x₀ → Π requires Qπ ≥ 0 and, for all small ε, a unique solution from (t,x) with square-integrable strategy and terminal value and E[X(T)] ≥ L(t,x); reason: the printed set makes the uniqueness clauses false: with m = d = 1, r = 0, b = σ = 1, Q = 0, T = 1, x₀ = γ = 1, ψ ≡ 1, the strategy π̃ ≡ e − 1 is an equilibrium of (ii) under the printed Π, and it is not (2.12); and the printed Π can be empty for target (2.7). The corrected set is what (C.10), (C.11), p.26, test
--   - reading: Assumption 1 (ii): I is "the n-dimensional identity matrix" → the m×m identity matrix; reason: σ(t)σ(t)⊤ is m×m, and n is the number of rows of Q
--   - encoding: a standard d-dimensional Brownian motion, with the filtration left implicit → IsStdBM: a filtered probability space with the usual conditions, Brownian on [0,T], coordinates given by the published BrownianOn, coordinate increments independent, vector increment independent of F r; reason: strong solutions live on the augmented Brownian filtration, which satisfies the usual conditions, and only [0,T] is used
--   - encoding: the Itô integral ∫π⊤σ dW → the sum over j of published HasItoIntegral integrals against W j, with the integrand set to 0 at the single time T, plus a.s. finite energy of π; reason: a strategy is a function on [0,T), the time T is null, and the energy clause follows from Assumption 1 (ii) for any Itô integrand
--   - encoding: E_t and var_t, conditional on the information at time t → at (t,x): mean and variance of the solution started at (t,x); along the agent's own path: condExp given F t; reason: p.7: the conditional law of X(T) depends on the wealth at time t only
--   - encoding: a feedback strategy is a measurable function on [0,T)×ℝ → a total function ℝ → ℝ → ℝ^m with measurability asked on [0,T)×ℝ only; reason: its values outside [0,T)×ℝ are never used
--   - encoding: Definition 1 takes for granted that var_t(X^π̂(T)) is defined for reachable (t,x) → IsEquilibrium also requires a unique solution of π̂ from each reachable (t,x), with L² terminal value; reason: so that (2.5) is not vacuous; this is automatic for the strategies of Theorem 1, which are affine in wealth with square-integrable coefficients
--   - encoding: 𝕏_t uses the distribution of X^π̂(t) conditional on the information at time 0 → the law of X^π̂(t) under P; reason: the start x₀ is deterministic, and the solution from it does not depend on the time-0 information
--   - encoding: Qπ(s,X(s)) ≥ 0, s ∈ [t,T), in feasibility → a.s., for all s ∈ [0,T) simultaneously; reason: the pathwise reading of the printed constraint
--   - reading: "π̂(t,x)/x is independent of x", undefined at x = 0 → π̂(t,x) = xû(t) on [0,T)×ℝ, with û right-continuous and square-integrable; reason: this is the proof's reading, p.25
--   - encoding: v*(t), the unique solution of (2.10), t ∈ [0,T) → a function v with IsQPSol at every t ∈ [0,T); reason: the solution is unique, so v = v* on [0,T), and v is not used elsewhere
-- source:
--   He & Jiang, Mean-Variance Portfolio Selection with Dynamic Targets for Expected Terminal Wealth, Math. Oper. Res. 47(1):587–615 (2022), doi:10.1287/moor.2021.1142, accepted manuscript, Theorem 1 (i), p.10

import Definitions.hex_53.hex_6d.Def_DynTargetMV_halfQuad
import Definitions.hex_27.hex_fa.Def_DynTargetMV_IsOptimal
import Definitions.hex_ee.hex_92.Def_DynTargetMV_Market_Assumption1
import Definitions.hex_af.hex_ea.Def_DynTargetMV_Market_Assumption2
import Definitions.hex_23.hex_85.Def_DynTargetMV_Market_Assumption3
import Definitions.hex_0f.hex_42.Def_DynTargetMV_Market_Assumption4
import Definitions.hex_64.hex_07.Def_DynTargetMV_Market_IsQPSol
import Definitions.hex_16.hex_39.Def_DynTargetMV_Market_RightContSqInt
import Definitions.hex_db.hex_df.Def_DynTargetMV_Market_IsEquilibrium
import Definitions.hex_95.hex_62.Def_DynTargetMV_IsStdBM
import Definitions.hex_d2.hex_de.Def_DynTargetMV_Market_targetGross

open MeasureTheory Set

namespace DynTargetMV

/-- **Theorem 1 (i).** For target (2.7), `π̂(t,x) = xv*(t)`, (2.11), is an equilibrium strategy, and any
equilibrium strategy such that `π̂(t,x)/x` is independent of `x` and right-continuous, square-integrable
in `t ∈ [0,T)` is given by (2.11). He & Jiang, *Mean-Variance Portfolio Selection with Dynamic Targets for Expected Terminal Wealth*,
Math. Oper. Res. 47(1):587–615 (2022), doi:10.1287/moor.2021.1142, accepted manuscript, Theorem 1 (i), p.10.

**Formalization Note** "π̂(t,x)/x is independent of x and right-continuous, square-integrable" is read as
in the proof (p.25): `π̂(t,x) = xû(t)` on `[0,T) × ℝ` with `û` right-continuous and square-integrable.
Equilibrium is Definition 1 with the corrected `Π`. -/
theorem theorem_1_i {m d n : ℕ} (M : Market m d n) (hA1 : M.Assumption1)
    (hA2 : M.Assumption2) {ψ : ℝ → ℝ} (hA3 : M.Assumption3 ψ) {v : ℝ → Fin m → ℝ}
    (hv : ∀ t ∈ Ico 0 M.T, M.IsQPSol ψ t (v t)) (hA4 : M.Assumption4 v)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ mΩ}
    {W : Fin d → ℝ → Ω → ℝ} (hW : IsStdBM P F W M.T) :
    M.IsEquilibrium P F W (M.targetGross ψ) (fun t x => x • v t) ∧
      ∀ (πh : ℝ → ℝ → Fin m → ℝ) (û : ℝ → Fin m → ℝ),
        M.IsEquilibrium P F W (M.targetGross ψ) πh → M.RightContSqInt û →
        (∀ t ∈ Ico 0 M.T, ∀ x, πh t x = x • û t) →
        ∀ t ∈ Ico 0 M.T, ∀ x, πh t x = x • v t := by sorry

end DynTargetMV
