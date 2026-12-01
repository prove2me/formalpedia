-- Prove2me | Theorems.hex_5d.hex_44.Thm_GreedyUniformity_tree_uniformFibres_iff_card_le_two
-- name    : GreedyUniformity.tree_uniformFibres_iff_card_le_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:01:39.818162+00:00
-- url     : https://prove2.me/theorems/5d44f802-5e52-529f-910f-cd364a2521e8
-- title:
--   Greedy Uniformity: tree uniform Fibres iff card le two
-- statement:
--   A finite tree has uniform greedy fibres exactly when it has at most two vertices.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/TheoremA.lean#L52-L60
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/TheoremA.lean#L52-L60

module
public import Definitions.hex_65.hex_03.Def_GreedyUniformity_TreeA
public import Definitions.hex_75.hex_94.Def_GreedyUniformity_TheoremA
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem GreedyUniformity.tree_uniformFibres_iff_card_le_two
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree) :
    UniformFibres G ↔ Fintype.card V ≤ 2 := by sorry
