-- Prove2me | Theorems.hex_82.hex_7a.Thm_GreedyUniformity_selected_order_precedes_pendantLeaf
-- name    : GreedyUniformity.selected_order_precedes_pendantLeaf
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:56:59.910867+00:00
-- url     : https://prove2.me/theorems/827ac650-06c8-5c8c-ae0d-391e153d2ea7
-- title:
--   Greedy Uniformity: selected order precedes pendant Leaf
-- statement:
--   The Greedy Uniformity construction uses the selected order precedes pendant Leaf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MultiLeaf.lean#L18-L35
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MultiLeaf.lean#L18-L35

module
public import Definitions.hex_08.hex_0c.Def_GreedyUniformity_Marginal
public import Definitions.hex_4e.hex_c4.Def_GreedyUniformity_OrderCount
public import Definitions.hex_5d.hex_71.Def_GreedyUniformity_MultiLeaf
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem GreedyUniformity.selected_order_precedes_pendantLeaf
    {y z x : V}
    (hleaf : ∀ q : V, G.Adj y q → q ≠ z → G.degree q = 1)
    (hx : x ∈ pendantLeaves G y z)
    {l : List V} (hl : IsVertexOrder l)
    (hyout : y ∈ greedyOutput G l) :
    Precedes l y x := by sorry
