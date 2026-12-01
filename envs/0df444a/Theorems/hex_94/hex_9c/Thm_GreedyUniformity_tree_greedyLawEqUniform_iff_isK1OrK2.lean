-- Prove2me | Theorems.hex_94.hex_9c.Thm_GreedyUniformity_tree_greedyLawEqUniform_iff_isK1OrK2
-- name    : GreedyUniformity.tree_greedyLawEqUniform_iff_isK1OrK2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:02:48.730386+00:00
-- url     : https://prove2.me/theorems/949c7374-6388-56d4-a631-7a796047a17e
-- title:
--   Greedy Uniformity: tree greedy Law Eq Uniform iff is K1 Or K2
-- statement:
--   Frozen Theorem A in the repository's graph-isomorphism formulation.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/TheoremA.lean#L158-L162
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/TheoremA.lean#L158-L162

module
public import Definitions.hex_65.hex_03.Def_GreedyUniformity_TreeA
public import Definitions.hex_75.hex_94.Def_GreedyUniformity_TheoremA
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem GreedyUniformity.tree_greedyLawEqUniform_iff_isK1OrK2
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree) :
    GreedyLawEqUniform G ↔ IsK1OrK2 G := by sorry
