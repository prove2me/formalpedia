-- Prove2me | Theorems.hex_51.hex_ed.Thm_ScreeningFrontiers_theorem_4
-- name    : ScreeningFrontiers.theorem_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T22:01:01.336751+00:00
-- url     : https://prove2.me/theorems/51edc17c-4bb0-51cf-9bbf-719d58fd0df7
-- title:
--   Theorem 4 (Characterization) — robust profit-optimality of a finite OIE menu iff generalized frontier
-- statement:
--   Suppose $v\ge0$ and $Y\ni\emptyset$ is a finite menu, strictly ordered by surplus, with the ordered incremental elasticity property. Then $Y$ is an optimal menu for profit maximization ($\lambda\equiv0$) under every Borel probability distribution of types on $[\underline t,\overline t]$ if and only if $Y$ is a generalized frontier.
--
--   Differences from the source:
--   - encoding: X a compact metric space → a compact metrizable topological space with its Borel σ-algebra; reason: no statement depends on the choice of metric
--   - encoding: covering via weak single crossing of demand curves at every quantile q ∈ [0,1]; ⪯st via monotone functions h on X⋆ → type-space single crossing at every type t ∈ [t̲,t̄]; bounded measurable test functions monotone on X⋆; A a compact set of probability measures in the weak topology; reason: equivalent formulations (q = 1 − F(t)); the expectations of monotone h must exist
--   - encoding: ordered incremental elasticity property η(x_{s₂},q|x_{s₁}) > η(x_{s₃},q|x_{s₂}) for q ∈ (0,1), incremental demand curves downward sloping → footnote 17's type-space form on interior types, increments nondecreasing in t; reason: equivalent (p. 16, footnote 17)
--   - encoding: mechanisms are measurable maps → measurable maps whose value and payment are integrable under the type distribution; reason: automatic for IC/IR mechanisms: the indirect utility is monotone and bounded, so payments are bounded
--   - encoding: every Borel type distribution → every probability measure on ℝ concentrated on [t̲,t̄] (atoms allowed); reason: same distributions
--   - reading: Y a finite surplus-ordered menu → Y finite with ∅ = o ∈ Y, strictly surplus-ordered with the ordered incremental elasticity property; reason: Appendix A.5, p. 68: Y = {∅, y₁, …, y_m}
-- source:
--   Frank Yang, Screening Frontiers, arXiv:2602.20087v2, Theorem 4, p. 19

import Mathlib
import Definitions.hex_e4.hex_4d.Def_ScreeningFrontiers_Mechanisms
import Definitions.hex_9a.hex_0d.Def_ScreeningFrontiers_Orders
import Definitions.hex_01.hex_81.Def_ScreeningFrontiers_GeneralizedFrontier

open MeasureTheory Set

namespace ScreeningFrontiers

/-- **Theorem 4 (Characterization)** (arXiv:2602.20087v2, Theorem 4, p. 19). Suppose `v(x,t) ≥ 0`
for all `x` and `t`, and `Y` is a finite surplus-ordered menu satisfying the ordered incremental
elasticity property. Then `Y` is optimal for profit maximization under every Borel type
distribution if and only if `Y` is a generalized frontier.

The menu `Y` contains the outside option `o` (`Y = {∅, y₁, …, y_m}`, Appendix A.5, p. 68).
"Optimal for profit maximization under every Borel type distribution" means: for every Borel
probability measure `μ` on `ℝ` concentrated on `T = [t̲, t̄]` (atoms allowed), `Y` is an optimal
menu with welfare weight `λ ≡ 0`. -/
theorem theorem_4 {X : Type*} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (tl th : ℝ) (o : X) (v vt : X → ℝ → ℝ) (hM : IsScreeningModel tl th o v vt)
    (hv : ∀ x, ∀ t ∈ Icc tl th, 0 ≤ v x t)
    (Y : Set X) (hYfin : Y.Finite) (hoY : o ∈ Y) (hOIE : HasOIE v vt tl th Y) :
    (∀ μ : Measure ℝ, IsTypeDistribution (Icc tl th) μ →
        OptimalMenu v (Icc tl th) univ μ (fun _ => 0) Y) ↔
      IsGeneralizedFrontier v tl th Y := by sorry

end ScreeningFrontiers
