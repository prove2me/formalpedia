-- Prove2me | Theorems.hex_7b.hex_76.Thm_ScreeningFrontiers_theorem_3
-- name    : ScreeningFrontiers.theorem_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T22:01:01.601769+00:00
-- url     : https://prove2.me/theorems/7b76a419-0c26-5d49-bf5f-26888345f80f
-- title:
--   Theorem 3 — generalized frontiers are optimal menus, and optimal among stochastic mechanisms under ordered incremental elasticity
-- statement:
--   In the main model, let $X^\star$ be a generalized frontier. For every admissible type distribution and redistributive welfare weight: (1) $X^\star\cup\{\emptyset\}$ is an optimal menu; (2) if moreover $X^\star\cup\{\emptyset\}$ is strictly ordered by surplus with the ordered incremental elasticity property, then some deterministic IC and IR mechanism using only $X^\star\cup\{\emptyset\}$ is optimal among all IC and IR stochastic mechanisms.
--
--   Differences from the source:
--   - encoding: allocation space X augmented with the outside option ∅ (p. 10, footnote 11) → a compact metrizable space X with an isolated point o, v(o,·) = 0; the menu is stated as Xs ∪ {o}; reason: same objects: every menu contains ∅
--   - encoding: X a compact metric space → a compact metrizable topological space with its Borel σ-algebra; reason: no statement depends on the choice of metric
--   - encoding: covering via weak single crossing of demand curves at every quantile q ∈ [0,1]; ⪯st via monotone functions h on X⋆ → type-space single crossing at every type t ∈ [t̲,t̄]; bounded measurable test functions monotone on X⋆; A a compact set of probability measures in the weak topology; reason: equivalent formulations (q = 1 − F(t)); the expectations of monotone h must exist
--   - encoding: ordered incremental elasticity property η(x_{s₂},q|x_{s₁}) > η(x_{s₃},q|x_{s₂}) for q ∈ (0,1), incremental demand curves downward sloping → footnote 17's type-space form on interior types, increments nondecreasing in t; reason: equivalent (p. 16, footnote 17)
--   - encoding: mechanisms are measurable maps → measurable maps whose value and payment are integrable under the type distribution; reason: automatic for IC/IR mechanisms: the indirect utility is monotone and bounded, so payments are bounded
--   - encoding: F continuously differentiable with a positive density f on [t̲,t̄] → a density f continuous and positive on [t̲,t̄] with ∫ f = 1, t̲ < t̄; reason: same distributions
--   - reading: "the generalized frontier has surplus-ordered demand curves satisfying the ordered incremental elasticity property" → X⋆ ∪ {∅} is strictly surplus-ordered and has the ordered incremental elasticity property; reason: menus contain ∅ (footnote 11); with this property the order of the generalized frontier is necessarily the surplus order, since its increments are strictly increasing in t
-- source:
--   Frank Yang, Screening Frontiers, arXiv:2602.20087v2, Theorem 3, p. 19

import Mathlib
import Definitions.hex_e4.hex_4d.Def_ScreeningFrontiers_Mechanisms
import Definitions.hex_9a.hex_0d.Def_ScreeningFrontiers_Orders
import Definitions.hex_01.hex_81.Def_ScreeningFrontiers_GeneralizedFrontier

open MeasureTheory Set

namespace ScreeningFrontiers

/-- **Theorem 3** (arXiv:2602.20087v2, Theorem 3, p. 19). Any generalized frontier is an optimal
menu. Moreover, if the generalized frontier has surplus-ordered demand curves satisfying the
ordered incremental elasticity property, then it is optimal among stochastic mechanisms.

In the main model, let `Xs` be a generalized frontier. For every admissible type distribution and
every redistributive welfare weight: (1) `Xs ∪ {o}` is an optimal menu; (2) if moreover the menu
`Xs ∪ {o}` is strictly ordered by surplus with the ordered incremental elasticity property, then
`Xs ∪ {o}` is optimal among stochastic mechanisms. -/
theorem theorem_3 {X : Type*} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (tl th : ℝ) (o : X) (v vt : X → ℝ → ℝ) (hM : IsScreeningModel tl th o v vt)
    (Xs : Set X) (hXs : IsGeneralizedFrontier v tl th Xs)
    (f : ℝ → ℝ) (hf : IsAdmissibleDensity tl th f)
    (lam : ℝ → ℝ) (hlam : IsRedistributive (Icc tl th) (densityMeasure tl th f) lam) :
    OptimalMenu v (Icc tl th) univ (densityMeasure tl th f) lam (insert o Xs) ∧
      (HasOIE v vt tl th (insert o Xs) →
        OptimalAmongStochastic v (Icc tl th) univ (densityMeasure tl th f) lam (insert o Xs)) := by sorry

end ScreeningFrontiers
