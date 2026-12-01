-- Prove2me | Theorems.hex_90.hex_a2.Thm_GreedyUniformity_idxOf_map_equiv
-- name    : GreedyUniformity.idxOf_map_equiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:53:01.412194+00:00
-- url     : https://prove2.me/theorems/90a25d9c-ebf3-5ec7-905f-ea8a638fdcd7
-- title:
--   Greedy Uniformity: idx Of map equiv
-- statement:
--   The Greedy Uniformity construction uses the idx Of map equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/OrderCount.lean#L13-L22
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/OrderCount.lean#L13-L22

module
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge
public import Definitions.hex_4e.hex_c4.Def_GreedyUniformity_OrderCount
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem GreedyUniformity.idxOf_map_equiv (σ : Equiv.Perm V) (l : List V) (x : V) :
    (l.map σ).idxOf (σ x) = l.idxOf x := by sorry
