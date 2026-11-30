-- Prove2me | Theorems.hex_ae.hex_60.Thm_CollectiveTreeExploration_Async_Upper_power_regular
-- name    : CollectiveTreeExploration.Async.Upper.power_regular
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:35:35.759142+00:00
-- url     : https://prove2.me/theorems/ae60d605-35a7-5d47-95b1-fbab190cee9b
-- title:
--   Elongation plans of the power strategy have a first blocking time
-- statement:
--   Fix $k$ and let $S_k$ be the tree-mining strategy of Section 3.1 (the power-regularizer strategy). Consider any game state (a weighted tree $T$ with integral miner configuration $x$) and any leaf $l\ne r$ with $x_l\ge 2$, so that an elongation of $l$ is allowed. Let $s\mapsto x(s)$ be the trajectory that $S_k$ prescribes while $l$ is elongated by $s\ge0$ (phases of constant configuration separated by repairs). If the number of miners at $l$ drops below $2$ at some time $s_1\ge 0$, i.e. $x_l(s_1)<2$, then there is a first such time: there exists $s_0\in[0,s_1]$ with
--   $$x_l(s_0)<2\quad\text{and}\quad x_l(s)\ge 2\ \text{ for all } 0\le s<s_0 .$$
--
--   Thus the set of times at which the elongation of $l$ is blocked is either empty or has a least element, so that the elongation can always be carried out up to (and including) the moment it becomes blocked. This regularity is what the tree-mining reduction needs from a strategy.
--
--   **Formalization Note** The trajectory is `elongTrajectory` of `Def_CollectiveTreeExploration_Async_PowerStrategy`, a right-continuous piecewise constant function of the elongation time.
-- source:
--   Cosson–Massoulié, Polylogarithmic Collective Tree Exploration, STOC 2027 submission #263, Section 3.1 rule a) (p.7): the trajectory during an elongation consists of phases separated by repairs at the first time a leaf is overloaded.

import Mathlib
import Definitions.hex_0f.hex_62.Def_CollectiveTreeExploration_Async_PowerStrategy

namespace CollectiveTreeExploration.Async.Upper

theorem power_regular (k : ℕ) : ∀ (past : List Event) (st : GState) (l : ℕ), ElongAllowed st l →
    ∀ s₁ : ℝ, 0 ≤ s₁ → (powerStrategy k).elongPlan past st l s₁ l < 2 →
      ∃ s₀ : ℝ, 0 ≤ s₀ ∧ s₀ ≤ s₁ ∧ (powerStrategy k).elongPlan past st l s₀ l < 2 ∧
        ∀ s : ℝ, 0 ≤ s → s < s₀ → 2 ≤ (powerStrategy k).elongPlan past st l s l := by sorry

end CollectiveTreeExploration.Async.Upper
