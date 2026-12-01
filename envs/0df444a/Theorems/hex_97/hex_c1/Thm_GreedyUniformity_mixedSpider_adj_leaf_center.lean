-- Prove2me | Theorems.hex_97.hex_c1.Thm_GreedyUniformity_mixedSpider_adj_leaf_center
-- name    : GreedyUniformity.mixedSpider_adj_leaf_center
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:55:54.902166+00:00
-- url     : https://prove2.me/theorems/97c1a1e2-3906-5738-a8c0-1d6dfdc6976a
-- title:
--   Greedy Uniformity: mixed Spider adj leaf center
-- statement:
--   The Greedy Uniformity construction uses the mixed Spider adj leaf center property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpider.lean#L59-L63
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpider.lean#L59-L63

module
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge
public import Definitions.hex_41.hex_94.Def_GreedyUniformity_MixedSpider
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity

theorem GreedyUniformity.mixedSpider_adj_leaf_center
    {k l : ℕ} (r : Fin l) :
    (mixedSpider k l).Adj (.leaf r) .center := by sorry
