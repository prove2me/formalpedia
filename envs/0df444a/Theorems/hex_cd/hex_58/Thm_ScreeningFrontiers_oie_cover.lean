-- Prove2me | Theorems.hex_cd.hex_58.Thm_ScreeningFrontiers_oie_cover
-- name    : ScreeningFrontiers.oie_cover
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T01:56:51.162312+00:00
-- url     : https://prove2.me/theorems/cd589aaa-c393-5a3a-a65c-1a9088eef203
-- title:
--   Mean-preserving contraction onto adjacent elements under ordered incremental elasticities
-- statement:
--   In the main model, let $Y$ be a compact menu that contains $\varnothing$ and has the ordered incremental elasticity property. Let $t$ be an interior type.
--
--   Suppose every allocation $x$ is covered from below at $t$ by some lottery on $Y$: there is a lottery $a_x$ on $Y$ with $v(a_x,t) = v(x,t)$ and $v(a_x, s) \le v(x,s)$ for all $s \ge t$. Then every lottery $c$ on $X$ is covered from below at $t$ by a lottery $a$ on two adjacent elements of $Y$ in the surplus order:
--   $$v(a,t) = v(c,t), \qquad v(a,s) \le v(c,s) \ \text{ for all } s \in [t, \overline t].$$
--
--   The ordered incremental elasticity property makes the utilities of higher types a convex transformation of those of type $t$ along $Y$. The adjacent two-point lottery is therefore a mean-preserving contraction in the utility space of type $t$.
-- source:
--   Frank Yang, Screening Frontiers, arXiv:2602.20087v2, proof of Theorem 2 under a finite allocation space, Appendix A.2.1, pp. 61–62

import Mathlib
import Definitions.hex_e4.hex_4d.Def_ScreeningFrontiers_Mechanisms
import Definitions.hex_9a.hex_0d.Def_ScreeningFrontiers_Orders
import Definitions.hex_01.hex_81.Def_ScreeningFrontiers_GeneralizedFrontier
import Definitions.hex_30.hex_27.Def_ScreeningFrontiers_AdjLottery

open MeasureTheory Set

namespace ScreeningFrontiers

/-- **Mean-preserving contraction onto adjacent elements** (arXiv:2602.20087v2, proof of Theorem 2,
Appendix A.2.1, pp. 61–62). In the main model let `Y` be a compact menu containing the outside
option with the ordered incremental elasticity property, and `t` an interior type. Suppose every
allocation `x` is covered from below at `t` by some lottery on `Y` (same value for type `t`, weakly
lower value for every higher type). Then every lottery `c` on `X` is covered from below at `t` by a
lottery on two adjacent elements of `Y` (in the surplus order): it gives type `t` the value of `c`
and every higher type at most the value of `c`. -/
theorem oie_cover {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (tl th : ℝ) (o : X) (v vt : X → ℝ → ℝ) (hM : IsScreeningModel tl th o v vt)
    (Y : Set X) (hY : IsCompact Y) (hoY : o ∈ Y) (hOIE : HasOIE v vt tl th Y)
    (t : ℝ) (ht : t ∈ Ioo tl th) (c : Measure X) (hc : IsProbabilityMeasure c)
    (hcov : ∀ x : X, ∃ a : Measure X, IsLotteryOn Y a ∧ lotteryValue v a t = v x t ∧
      ∀ s ∈ Icc tl th, t ≤ s → lotteryValue v a s ≤ v x s) :
    ∃ a ∈ adjLotteries (surplusLE v tl th) Y, lotteryValue v a t = lotteryValue v c t ∧
      ∀ s ∈ Icc tl th, t ≤ s → lotteryValue v a s ≤ lotteryValue v c s := by sorry

end ScreeningFrontiers
