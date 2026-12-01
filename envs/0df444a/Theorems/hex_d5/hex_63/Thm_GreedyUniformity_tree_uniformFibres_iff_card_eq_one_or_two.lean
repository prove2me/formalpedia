-- Prove2me | Theorems.hex_d5.hex_63.Thm_GreedyUniformity_tree_uniformFibres_iff_card_eq_one_or_two
-- name    : GreedyUniformity.tree_uniformFibres_iff_card_eq_one_or_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:01:41.649444+00:00
-- url     : https://prove2.me/theorems/d563610c-1d77-562c-83c6-7136453622cd
-- title:
--   Greedy Uniformity: tree uniform Fibres iff card eq one or two
-- statement:
--   Cardinal form of the exact (K_1/K_2) obstruction for finite trees.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/TheoremA.lean#L63-L69
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/TheoremA.lean#L63-L69

module
public import Definitions.hex_65.hex_03.Def_GreedyUniformity_TreeA
public import Definitions.hex_75.hex_94.Def_GreedyUniformity_TheoremA
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem GreedyUniformity.tree_uniformFibres_iff_card_eq_one_or_two
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree) :
    UniformFibres G ↔ Fintype.card V = 1 ∨ Fintype.card V = 2 := by sorry
