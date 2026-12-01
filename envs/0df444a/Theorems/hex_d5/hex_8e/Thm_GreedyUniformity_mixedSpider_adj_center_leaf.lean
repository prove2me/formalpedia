-- Prove2me | Theorems.hex_d5.hex_8e.Thm_GreedyUniformity_mixedSpider_adj_center_leaf
-- name    : GreedyUniformity.mixedSpider_adj_center_leaf
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:55:52.797246+00:00
-- url     : https://prove2.me/theorems/d58ec62b-e40a-5a03-893d-974b71823a0d
-- title:
--   Greedy Uniformity: mixed Spider adj center leaf
-- statement:
--   The Greedy Uniformity construction uses the mixed Spider adj center leaf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpider.lean#L54-L57
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpider.lean#L54-L57

module
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge
public import Definitions.hex_41.hex_94.Def_GreedyUniformity_MixedSpider
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity

theorem GreedyUniformity.mixedSpider_adj_center_leaf
    {k l : ℕ} (r : Fin l) :
    (mixedSpider k l).Adj .center (.leaf r) := by sorry
