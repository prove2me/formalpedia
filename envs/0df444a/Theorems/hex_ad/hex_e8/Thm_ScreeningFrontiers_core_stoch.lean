-- Prove2me | Theorems.hex_ad.hex_e8.Thm_ScreeningFrontiers_core_stoch
-- name    : ScreeningFrontiers.core_stoch
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T01:57:16.270837+00:00
-- url     : https://prove2.me/theorems/ade83db0-ea50-5206-9f2f-7a443b3bcfd8
-- title:
--   A chain covering all lotteries is optimal among stochastic mechanisms
-- statement:
--   This is the main model with types $T = [\underline t, \overline t]$. Let $(Y, \preceq)$ be a nonempty compact chain along which $v$ has strictly increasing differences, and $A$ a set of lotteries on $Y$ totally ordered by $\preceq_{st}$.
--
--   Suppose every lottery $c \in \Delta(X)$ is covered from below by $A$ at every type $t$ of a dense set $T_0$ with $\mu(T \setminus T_0) = 0$: some $a \in A$ has
--   $$v(a,t) = v(c,t), \qquad v(a,s) \le v(c,s) \ \text{ for all } s \ge t .$$
--   Then $Y$ is optimal among stochastic mechanisms: some deterministic IC and IR mechanism with allocations in $Y$ does at least as well as every IC and IR stochastic mechanism $T \to \Delta(X) \times \mathbb R$.
--
--   The paper's proofs of Theorem 2 and of the stochastic part of Theorem 3 establish this statement. The ordered incremental elasticity property yields the required covering by adjacent two-point lotteries.
-- source:
--   Frank Yang, Screening Frontiers, arXiv:2602.20087v2, proofs of Theorem 2 (Appendix A.2) and Theorem 3 (Appendix A.4, pp. 67–68)

import Mathlib
import Definitions.hex_e4.hex_4d.Def_ScreeningFrontiers_Mechanisms
import Definitions.hex_9a.hex_0d.Def_ScreeningFrontiers_Orders
import Definitions.hex_01.hex_81.Def_ScreeningFrontiers_GeneralizedFrontier
import Definitions.hex_30.hex_27.Def_ScreeningFrontiers_AdjLottery

open MeasureTheory Set

namespace ScreeningFrontiers

/-- **A chain covering all lotteries is optimal among stochastic mechanisms**
(arXiv:2602.20087v2, proofs of Theorems 2 and 3, Appendix A.2 and A.4). Let `Y` be a compact
chain `(Y, r)` along which `v` has strictly increasing differences, and `A` a set of lotteries on
`Y` totally ordered by `⪯st`, such that every lottery `c` on `X` is covered from below by `A` at
every type of a dense set `T0` of full measure. Then `Y` is optimal among stochastic mechanisms
for the type distribution and the redistributive welfare weight. -/
theorem core_stoch {X : Type*} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (tl th : ℝ) (htl : tl < th) (v : X → ℝ → ℝ)
    (hv : ContinuousOn (fun z : X × ℝ => v z.1 z.2) (univ ×ˢ Icc tl th))
    (hvmono : ∀ x, MonotoneOn (v x) (Icc tl th))
    (Y : Set X) (hY : IsCompact Y) (hYne : Y.Nonempty) (r : X → X → Prop) (hr : IsTotalOn r Y)
    (hsid : ∀ x ∈ Y, ∀ y ∈ Y, r x y → x ≠ y → StrictMonoOn (fun t => v y t - v x t) (Icc tl th))
    (A : Set (Measure X)) (hA : ∀ a ∈ A, IsLotteryOn Y a)
    (hAtot : ∀ a ∈ A, ∀ b ∈ A, stLE r Y a b ∨ stLE r Y b a)
    (T0 : Set ℝ) (hT0 : T0 ⊆ Icc tl th) (hT0d : ∀ t ∈ Icc tl th, ∀ ε > 0, ∃ s ∈ T0, |s - t| < ε)
    (hcov : ∀ c : Measure X, IsProbabilityMeasure c → ∀ t ∈ T0, ∃ a ∈ A,
      lotteryValue v a t = lotteryValue v c t ∧
      ∀ s ∈ Icc tl th, t ≤ s → lotteryValue v a s ≤ lotteryValue v c s)
    (μ : Measure ℝ) (hμ : IsTypeDistribution (Icc tl th) μ) (hμ0 : μ (Icc tl th \ T0) = 0)
    (lam : ℝ → ℝ) (hlam : IsRedistributive (Icc tl th) μ lam) :
    OptimalAmongStochastic v (Icc tl th) univ μ lam Y := by sorry

end ScreeningFrontiers
