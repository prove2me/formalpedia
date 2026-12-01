-- Prove2me | Theorems.hex_b2.hex_7b.Thm_GreedyUniformity_mixedSpider_not_adj_inner_leaf
-- name    : GreedyUniformity.mixedSpider_not_adj_inner_leaf
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:56:01.989664+00:00
-- url     : https://prove2.me/theorems/b27b1c06-f7b8-5b10-a368-9d48db0d77b7
-- title:
--   Greedy Uniformity: mixed Spider not adj inner leaf
-- statement:
--   The Greedy Uniformity construction uses the mixed Spider not adj inner leaf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpider.lean#L70-L73
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpider.lean#L70-L73

module
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge
public import Definitions.hex_41.hex_94.Def_GreedyUniformity_MixedSpider
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity

theorem GreedyUniformity.mixedSpider_not_adj_inner_leaf
    {k l : ℕ} (i : Fin k) (r : Fin l) :
    ¬ (mixedSpider k l).Adj (.inner i) (.leaf r) := by sorry
