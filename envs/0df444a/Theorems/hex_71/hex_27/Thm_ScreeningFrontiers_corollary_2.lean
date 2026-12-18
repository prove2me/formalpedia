-- Prove2me | Theorems.hex_71.hex_27.Thm_ScreeningFrontiers_corollary_2
-- name    : ScreeningFrontiers.corollary_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T22:01:37.43209+00:00
-- url     : https://prove2.me/theorems/7127446e-46c5-5ce4-988f-1b31037ed733
-- title:
--   Corollary 2 (Demand Profile and Minimal Optimality) — the demand-profile mechanism is stochastically optimal; interior frontiers are minimal optimal
-- statement:
--   Profit maximization ($\lambda\equiv0$), main model, admissible type distribution. For a differentiable strong frontier $X^\star=\{\xi_s\}_{s\in[0,1]}$: (1) a nonincreasing selection $q^\star(s)\in\arg\max_{q\in[0,1]}\Delta P(s,q)q$ exists; (2) for every such selection the demand-profile mechanism is IC, IR, uses only $X^\star$, and is at least as good as every IC and IR stochastic mechanism into $\Delta(X)$; (3) if the frontier is interior, every closed $X'\subseteq X^\star$ for which $X'\cup\{\emptyset\}$ is an optimal menu has index set $\{s:\xi_s\in X'\}$ of Lebesgue measure $1$.
--
--   Differences from the source:
--   - encoding: allocation space X augmented with the outside option ∅ (p. 10, footnote 11) → a compact metrizable space X with an isolated point o, v(o,·) = 0; the menu is stated as Xs ∪ {o}; reason: same objects: every menu contains ∅
--   - encoding: X a compact metric space → a compact metrizable topological space with its Borel σ-algebra; reason: no statement depends on the choice of metric
--   - encoding: surplus and elasticity orders defined on demand curves P(x,q) = v(x,F⁻¹(1−q)), strict for q ∈ (0,1) → type-space forms (1), (2) of p. 12 on [t̲,t̄], strict on (t̲,t̄), with d/dt log v = v_t / v; reason: equivalent because F is a strictly increasing bijection [t̲,t̄] → [0,1] (p. 12, footnote 13)
--   - encoding: ordered incremental elasticity property η(x_{s₂},q|x_{s₁}) > η(x_{s₃},q|x_{s₂}) for q ∈ (0,1), incremental demand curves downward sloping → footnote 17's type-space form on interior types, increments nondecreasing in t; reason: equivalent (p. 16, footnote 17)
--   - encoding: mechanisms are measurable maps → measurable maps whose value and payment are integrable under the type distribution; reason: automatic for IC/IR mechanisms: the indirect utility is monotone and bounded, so payments are bounded
--   - encoding: F continuously differentiable with a positive density f on [t̲,t̄] → a density f continuous and positive on [t̲,t̄] with ∫ f = 1, t̲ < t̄; reason: same distributions
--   - reading: differentiable strong frontier, index normalized to s ∈ [0,1] → the index starts at the outside option, ξ 0 = o; reason: the upgrade prices and the bound ∫₀¹ max_q ∆P(s,q)q ds (pp. 17–18) price every unit as an upgrade from s = 0
--   - reading: "the demand profile method yields a mechanism" → a nonincreasing selection exists, and every nonincreasing selection's mechanism (type t gets the largest s with q⋆(s) ≥ 1 − F(t), price ∫₀^s ∆P(r,q⋆(r))dr) is optimal; reason: p. 18 asserts existence of a nonincreasing selection and validity of the method for it
--   - encoding: minimal optimal: every closed optimal X′ ⊂ X⋆ equals {x_s}_{s∈S′} with S′ of Lebesgue measure 1 → closed X′ ⊆ ξ([0,1]) with X′ ∪ {∅} an optimal menu (same F, λ ≡ 0) has {s ∈ [0,1] : ξ s ∈ X′} of measure 1; reason: same notion; menus contain ∅
-- source:
--   Frank Yang, Screening Frontiers, arXiv:2602.20087v2, Corollary 2, p. 18

import Mathlib
import Definitions.hex_e4.hex_4d.Def_ScreeningFrontiers_Mechanisms
import Definitions.hex_9a.hex_0d.Def_ScreeningFrontiers_Orders
import Definitions.hex_9d.hex_d1.Def_ScreeningFrontiers_DemandProfile

open MeasureTheory Set

namespace ScreeningFrontiers

/-- **Corollary 2 (Demand Profile and Minimal Optimality)** (arXiv:2602.20087v2, Corollary 2,
p. 18). Suppose the objective is profit maximization (`λ ≡ 0`). For any differentiable strong
frontier `X⋆`, the demand profile method applied to `X⋆` yields a mechanism that is optimal among
all stochastic mechanisms, i.e. with allocation space `∆(X)`. Moreover, if such a frontier is
interior, then it is minimal optimal.

Stated in the main model for every admissible type distribution: (1) a nonincreasing selection
`q⋆` of upgrade monopoly quantities exists; (2) for every such selection the demand-profile
mechanism is IC, IR, uses only `X⋆` and is optimal among all IC and IR stochastic mechanisms
`T → ∆(X) × ℝ`; (3) if the frontier is interior, every closed `X' ⊆ X⋆` that is an optimal menu
has index set `{s ∈ [0,1] : ξ s ∈ X'}` of Lebesgue measure `1`. -/
theorem corollary_2 {X : Type*} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (tl th : ℝ) (o : X) (v vt : X → ℝ → ℝ) (hM : IsScreeningModel tl th o v vt)
    (f : ℝ → ℝ) (hf : IsAdmissibleDensity tl th f)
    (ξ : ℝ → X) (hξ : IsDiffStrongFrontier v vt o tl th ξ) :
    (∃ qs : ℝ → ℝ, IsDPSelection v tl th f ξ qs) ∧
      (∀ qs : ℝ → ℝ, IsDPSelection v tl th f ξ qs →
        Feasible v (Icc tl th) (ξ '' Icc 0 1) (densityMeasure tl th f) (dpMechanism v tl th f ξ qs) ∧
          ∀ m' : Mech (Measure X), StochFeasible v (Icc tl th) univ (densityMeasure tl th f) m' →
            objective (lotteryValue v) (densityMeasure tl th f) (fun _ => 0) m' ≤
              objective v (densityMeasure tl th f) (fun _ => 0) (dpMechanism v tl th f ξ qs)) ∧
      (IsInteriorFrontier v tl th f ξ →
        ∀ X' : Set X, X' ⊆ ξ '' Icc 0 1 → IsClosed X' →
          OptimalMenu v (Icc tl th) univ (densityMeasure tl th f) (fun _ => 0) (insert o X') →
            volume {s ∈ Icc (0 : ℝ) 1 | ξ s ∈ X'} = 1) := by sorry

end ScreeningFrontiers
