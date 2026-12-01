-- Prove2me | Theorems.hex_a7.hex_84.Thm_GreedyUniformity_mixedSpider_not_adj_outer_leaf
-- name    : GreedyUniformity.mixedSpider_not_adj_outer_leaf
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:56:12.443577+00:00
-- url     : https://prove2.me/theorems/a784dd01-fd27-5b34-8745-e605e1bef33f
-- title:
--   Greedy Uniformity: mixed Spider not adj outer leaf
-- statement:
--   The Greedy Uniformity construction uses the mixed Spider not adj outer leaf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpider.lean#L75-L78
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpider.lean#L75-L78

module
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge
public import Definitions.hex_41.hex_94.Def_GreedyUniformity_MixedSpider
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity

theorem GreedyUniformity.mixedSpider_not_adj_outer_leaf
    {k l : ℕ} (i : Fin k) (r : Fin l) :
    ¬ (mixedSpider k l).Adj (.outer i) (.leaf r) := by sorry
