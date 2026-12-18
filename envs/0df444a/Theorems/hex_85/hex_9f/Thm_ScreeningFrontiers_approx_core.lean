-- Prove2me | Theorems.hex_85.hex_9f.Thm_ScreeningFrontiers_approx_core
-- name    : ScreeningFrontiers.approx_core
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T01:56:51.146738+00:00
-- url     : https://prove2.me/theorems/859ff2ad-05e3-5ce8-bbb8-0d78b6be8eb6
-- title:
--   A covering chain approximately attains the value of any mechanism
-- statement:
--   This is the main model with types $T = [\underline t, \overline t]$, where $v$ is continuous and nondecreasing in $t$ and the allocation space $X$ is compact metrizable. Let $(Y, \preceq)$ be a nonempty compact chain along which $v(y,t) - v(x,t)$ is strictly increasing in $t$ for $x \prec y$. Let $A$ be a set of lotteries on $Y$ that is totally ordered by the induced stochastic dominance order $\preceq_{st}$.
--
--   Let $\mathcal C$ be a class of lotteries on $X$, and suppose every $c \in \mathcal C$ is *covered from below* by $A$ at every type $t$ of a dense set $T_0 \subseteq T$ with $\mu(T \setminus T_0) = 0$. That is, some $a \in A$ satisfies
--   $$v(a, t) = v(c, t), \qquad v(a, s) \le v(c, s) \ \text{ for all } s \ge t .$$
--
--   Then for every type distribution $\mu$, every redistributive welfare weight $\lambda$, every IC and IR stochastic mechanism $(c(t), p(t))$ with lotteries in $\mathcal C$, and every $\varepsilon > 0$, some IC and IR deterministic mechanism with allocations in $Y$ has objective at least the original objective minus $\varepsilon$.
--
--   The proof restricts the mechanism to finitely many representative types and covers their lotteries by $A$, which preserves downward IC (Step 1). It then applies downward sufficiency and purification (Steps 2–3) and extends the result back to all types.
-- source:
--   Frank Yang, Screening Frontiers, arXiv:2602.20087v2, Section 4 (Steps 1–3), pp. 22–28; proofs of Theorems 1–3, Appendices A.1, A.2 and A.4

import Mathlib
import Definitions.hex_e4.hex_4d.Def_ScreeningFrontiers_Mechanisms
import Definitions.hex_9a.hex_0d.Def_ScreeningFrontiers_Orders
import Definitions.hex_01.hex_81.Def_ScreeningFrontiers_GeneralizedFrontier
import Definitions.hex_30.hex_27.Def_ScreeningFrontiers_AdjLottery

open MeasureTheory Set

namespace ScreeningFrontiers

/-- **Approximate optimality of a covering chain** (arXiv:2602.20087v2, Sections 4.1–4.3 and
Appendix A.1, combined with a discretization of the types). Let `Y` be a compact chain `(Y, r)`
along which `v` has strictly increasing differences, and `A` a set of lotteries on `Y` totally
ordered by `⪯st`. Suppose every lottery `c` in a class `C` is *covered from below* by `A` at
every type `t` of a dense set `T0` of full measure: some `a ∈ A` gives type `t` the same value as
`c` and gives every higher type weakly less. Then every IC and IR stochastic mechanism with
lotteries in `C` is approximated, to within any `ε > 0`, by an IC and IR deterministic mechanism
with allocations in `Y`. -/
theorem approx_core {X : Type*} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (tl th : ℝ) (htl : tl < th) (v : X → ℝ → ℝ)
    (hv : ContinuousOn (fun z : X × ℝ => v z.1 z.2) (univ ×ˢ Icc tl th))
    (hvmono : ∀ x, MonotoneOn (v x) (Icc tl th))
    (Y : Set X) (hY : IsCompact Y) (hYne : Y.Nonempty) (r : X → X → Prop) (hr : IsTotalOn r Y)
    (hsid : ∀ x ∈ Y, ∀ y ∈ Y, r x y → x ≠ y → StrictMonoOn (fun t => v y t - v x t) (Icc tl th))
    (A : Set (Measure X)) (hA : ∀ a ∈ A, IsLotteryOn Y a)
    (hAtot : ∀ a ∈ A, ∀ b ∈ A, stLE r Y a b ∨ stLE r Y b a)
    (T0 : Set ℝ) (hT0 : T0 ⊆ Icc tl th) (hT0d : ∀ t ∈ Icc tl th, ∀ ε > 0, ∃ s ∈ T0, |s - t| < ε)
    (C : Set (Measure X))
    (hcov : ∀ c ∈ C, ∀ t ∈ T0, ∃ a ∈ A, lotteryValue v a t = lotteryValue v c t ∧
      ∀ s ∈ Icc tl th, t ≤ s → lotteryValue v a s ≤ lotteryValue v c s)
    (μ : Measure ℝ) (hμ : IsTypeDistribution (Icc tl th) μ) (hμ0 : μ (Icc tl th \ T0) = 0)
    (lam : ℝ → ℝ) (hlam : IsRedistributive (Icc tl th) μ lam)
    (m' : Mech (Measure X)) (hm' : StochFeasible v (Icc tl th) univ μ m')
    (hC : ∀ t ∈ Icc tl th, m'.alloc t ∈ C) (ε : ℝ) (hε : 0 < ε) :
    ∃ m : Mech X, Feasible v (Icc tl th) Y μ m ∧
      objective (lotteryValue v) μ lam m' - ε ≤ objective v μ lam m := by sorry

end ScreeningFrontiers
