-- Prove2me | Theorems.hex_a2.hex_ac.Thm_CollectiveTreeExploration_Async_Upper_reduction
-- name    : CollectiveTreeExploration.Async.Upper.reduction
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:37:27.351467+00:00
-- url     : https://prove2.me/theorems/a2ac9a5c-958b-4f89-b7fb-002c85cff5b0
-- title:
--   Tree-mining reduction for strategies with first blocking times
-- statement:
--   Let $k\ge 1$ and let $S$ be a strategy for the continuous tree-mining game with $k$ miners that maintains cumulative cost at most $F(D)$ on every play whose tree has depth at most $D$ (and is well formed). Assume moreover that the elongation plans of $S$ have first blocking times: whenever a leaf $l\ne r$ carrying $x_l\ge 2$ miners is elongated and the prescribed trajectory $s\mapsto x(s)$ has $x_l(s_1)<2$ for some $s_1\ge0$, there is $s_0\in[0,s_1]$ with $x_l(s_0)<2$ and $x_l(s)\ge2$ for all $0\le s<s_0$.
--
--   Then there is a legal deterministic asynchronous collective tree exploration algorithm $\mathcal A$ for $k$ agents such that, for every finite rooted tree $T$ with $n$ vertices and depth $D$ and every activation sequence $\sigma$, $\mathcal A$ explores $T$ in $N$ moves with
--   $$N\le 2n+4F(D)+20\,kD .$$
--
--   This is the tree-mining reduction of [CM24] (Theorem 2.1 of the source) with harmless extra slack. The regularity hypothesis is necessary in the formal game: without it a strategy may make every positive elongation illegal by letting $x_l$ dip below $2$ at times accumulating at $0$, which blocks all growth at no cost.
--
--   **Formalization Note** Strategies, plays, costs and `MaintainsCost` are those of `Def_CollectiveTreeExploration_Async_TreeMining`; exploration algorithms those of `Def_CollectiveTreeExploration_Async_Exploration`.
-- source:
--   Cosson–Massoulié, Polylogarithmic Collective Tree Exploration, STOC 2027 submission #263, Theorem 2.1 (p.6), citing Cosson–Massoulié 2024 (CM24) and Cosson 2024 (Cos24, Lemma 3.9 and Section 3).

import Mathlib
import Definitions.hex_6a.hex_9d.Def_CollectiveTreeExploration_Async_Exploration
import Definitions.hex_04.hex_49.Def_CollectiveTreeExploration_Async_TreeMining

namespace CollectiveTreeExploration.Async.Upper

theorem reduction (k : ℕ) (hk : 1 ≤ k) (F : ℝ → ℝ) (S : CTMStrategy k) (hS : MaintainsCost S F)
    (hReg : ∀ (past : List Event) (st : GState) (l : ℕ), ElongAllowed st l →
      ∀ s₁ : ℝ, 0 ≤ s₁ → S.elongPlan past st l s₁ l < 2 →
        ∃ s₀ : ℝ, 0 ≤ s₀ ∧ s₀ ≤ s₁ ∧ S.elongPlan past st l s₀ l < 2 ∧
          ∀ s : ℝ, 0 ≤ s → s < s₀ → 2 ≤ S.elongPlan past st l s l) :
    ∃ A : ExplorationAlgorithm k, LegalExploration A ∧ ∀ (T : ExpTree) (σ : ℕ → Fin k), ∃ N : ℕ,
      ExploredBy A T σ N ∧
        (N : ℝ) ≤ 2 * (T.size : ℝ) + 4 * F (T.depth : ℝ) + 20 * (k : ℝ) * (T.depth : ℝ) := by sorry

end CollectiveTreeExploration.Async.Upper
