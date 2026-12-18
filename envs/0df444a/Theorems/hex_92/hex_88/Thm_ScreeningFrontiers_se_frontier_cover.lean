-- Prove2me | Theorems.hex_92.hex_88.Thm_ScreeningFrontiers_se_frontier_cover
-- name    : ScreeningFrontiers.se_frontier_cover
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T01:57:18.116169+00:00
-- url     : https://prove2.me/theorems/9288d2b9-89b9-5a16-a2ba-546d46126dd9
-- title:
--   The reconstruction lottery covers every allocation from below
-- statement:
--   In the main model, let $X^\star$ be a surplus-elasticity frontier, $x$ any allocation, and $t \in (\underline t, \overline t)$ an interior type. The *reconstruction lottery* is supported on two adjacent elements $x_-(t) \preceq x_+(t)$ of the chain $X^\star \cup \{\varnothing\}$ (ordered by surplus). It satisfies
--   $$v(a, t) = v(x,t), \qquad v(a,s) \le v(x,s) \ \text{ for all } s \in [t, \overline t].$$
--
--   This is inequality (A.1) in the proof of the Reconstruction Lemma (Lemma 1): replacing $x$ by the reconstruction lottery leaves type $t$ indifferent and weakly lowers the payoff of every higher type that mimics $t$. Its proof uses Lemma 5.
-- source:
--   Frank Yang, Screening Frontiers, arXiv:2602.20087v2, Lemma 1 (Reconstruction), p. 24, and its proof (inequality (A.1)), pp. 47–49, with Lemma 5, p. 46

import Mathlib
import Definitions.hex_e4.hex_4d.Def_ScreeningFrontiers_Mechanisms
import Definitions.hex_9a.hex_0d.Def_ScreeningFrontiers_Orders
import Definitions.hex_01.hex_81.Def_ScreeningFrontiers_GeneralizedFrontier
import Definitions.hex_30.hex_27.Def_ScreeningFrontiers_AdjLottery

open MeasureTheory Set

namespace ScreeningFrontiers

/-- **Reconstruction covers every allocation from below** (arXiv:2602.20087v2, Lemma 1 and its
proof, inequality (A.1), pp. 47–49, with Lemma 5). In the main model let `Xs` be a
surplus-elasticity frontier. For every allocation `x` and every interior type `t`, the
reconstruction lottery — a lottery on two adjacent elements of the chain `Xs ∪ {∅}` (ordered by
surplus) — gives type `t` exactly the value `v(x,t)` and gives every higher type `s ≥ t` at most
`v(x,s)`. -/
theorem se_frontier_cover {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (tl th : ℝ) (o : X) (v vt : X → ℝ → ℝ) (hM : IsScreeningModel tl th o v vt) (Xs : Set X)
    (hXs : IsSEFrontier v vt o tl th Xs) (x : X) (t : ℝ) (ht : t ∈ Ioo tl th) :
    ∃ a ∈ adjLotteries (surplusLE v tl th) (insert o Xs), lotteryValue v a t = v x t ∧
      ∀ s ∈ Icc tl th, t ≤ s → lotteryValue v a s ≤ v x s := by sorry

end ScreeningFrontiers
