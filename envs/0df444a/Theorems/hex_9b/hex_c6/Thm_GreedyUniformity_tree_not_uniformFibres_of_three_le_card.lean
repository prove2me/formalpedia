-- Prove2me | Theorems.hex_9b.hex_c6.Thm_GreedyUniformity_tree_not_uniformFibres_of_three_le_card
-- name    : GreedyUniformity.tree_not_uniformFibres_of_three_le_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:00:54.64887+00:00
-- url     : https://prove2.me/theorems/9bc6b163-e17f-5394-9b67-2b5a7721adc9
-- title:
--   Greedy Uniformity: tree not uniform Fibres of three le card
-- statement:
--   Every finite tree on at least three vertices has non-uniform greedy fibres.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/TreeA.lean#L129-L153
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/TreeA.lean#L129-L153

module
public import Definitions.hex_25.hex_87.Def_GreedyUniformity_OneLeaf
public import Definitions.hex_65.hex_03.Def_GreedyUniformity_TreeA
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem GreedyUniformity.tree_not_uniformFibres_of_three_le_card
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    (hcard : 3 ≤ Fintype.card V) :
    ¬ UniformFibres G := by sorry
