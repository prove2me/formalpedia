-- Prove2me | Theorems.hex_62.hex_ba.Thm_GreedyUniformity_mixedSpider_adj_outer_inner_iff
-- name    : GreedyUniformity.mixedSpider_adj_outer_inner_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:55:58.753383+00:00
-- url     : https://prove2.me/theorems/62ba1090-1a47-5f0c-8f1e-4a5a212ebdf4
-- title:
--   Greedy Uniformity: mixed Spider adj outer inner iff
-- statement:
--   The Greedy Uniformity construction uses the mixed Spider adj outer inner iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpider.lean#L47-L52
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpider.lean#L47-L52

module
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge
public import Definitions.hex_41.hex_94.Def_GreedyUniformity_MixedSpider
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity

theorem GreedyUniformity.mixedSpider_adj_outer_inner_iff
    {k l : ℕ} (i j : Fin k) :
    (mixedSpider k l).Adj (.outer i) (.inner j) ↔ i = j := by sorry
