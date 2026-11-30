-- Prove2me | Theorems.hex_53.hex_c0.Thm_WeightedThreeSetPacking_Main_tree_slack_layer_cake
-- name    : WeightedThreeSetPacking.Main.tree_slack_layer_cake
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T18:43:14.279206+00:00
-- url     : https://prove2.me/theorems/53c0caec-ea3d-475b-979c-333f5bdd304c
-- title:
--   Tree slack inequality for square-locally-optimal sets (Lemma 2.4.5)
-- statement:
--   Let $(G,w,A,O)$ be a weighted conflict graph satisfying the standing assumptions, and suppose $A$ is square locally optimal for exchanges of at most $3s$ talons. For $v\in A$ let $C_v$ be its claw, $B_v=N(C_v,A)\setminus\{v\}$ its blockers and $\Delta_v=w^2(\{v\}\cup B_v)-w^2(C_v)$ its exchange slack. Then for every $U\subseteq A$ with $|U|\le s$,
--
--   $$\sum_{v\in U}\frac{\Delta_v}{w_v}\ \ge\ \sum_{v\in U}\ \sum_{u\in B_v\cap U}\frac{w_u^2}{w_v}.$$
--
--   This is Thiery's tree-slack lemma, stated for arbitrary bounded vertex sets instead of trees: every arc $u\to v$ inside $U$ contributes $w_u^2/w_v$ of slack. It is the source of the interior slack in the analysis of root and pendant trees.
-- source:
--   Thiery, Approximation Algorithms for Independence Systems, PhD thesis (QMUL 2023), Lemma 2.4.5 (used in Lemma 3.4.2); Tong and Xu, arXiv:2610.10036v1, Lemma 3.2

import Definitions.hex_37.hex_82.Def_WeightedThreeSetPacking_Main_Analysis

namespace WeightedThreeSetPacking.Main
open scoped BigOperators

theorem tree_slack_layer_cake {V : Type} [Fintype V] [DecidableEq V] (D : Analysis V)
    (hvalid : ValidAnalysis D) (s : ℕ) (hlocal : SquareLocal D s)
    (U : Finset V) (hUA : U ⊆ D.A) (hUs : U.card ≤ s) :
    ∑ v ∈ U, (∑ u ∈ blockers D v ∩ U, D.w u ^ 2) / D.w v ≤
      ∑ v ∈ U, exchangeSlack D v / D.w v := by sorry

end WeightedThreeSetPacking.Main
