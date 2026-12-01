-- Prove2me | Theorems.hex_79.hex_39.Thm_GreedyUniformity_map_equiv_isVertexOrder
-- name    : GreedyUniformity.map_equiv_isVertexOrder
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:53:02.186936+00:00
-- url     : https://prove2.me/theorems/7939667a-8cf1-5a8b-bea3-06e4a8560360
-- title:
--   Greedy Uniformity: map equiv is Vertex Order
-- statement:
--   The Greedy Uniformity construction uses the map equiv is Vertex Order property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/OrderCount.lean#L24-L37
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/OrderCount.lean#L24-L37

module
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge
public import Definitions.hex_4e.hex_c4.Def_GreedyUniformity_OrderCount
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem GreedyUniformity.map_equiv_isVertexOrder (σ : Equiv.Perm V) {l : List V}
    (hl : IsVertexOrder l) :
    IsVertexOrder (l.map σ) := by sorry
