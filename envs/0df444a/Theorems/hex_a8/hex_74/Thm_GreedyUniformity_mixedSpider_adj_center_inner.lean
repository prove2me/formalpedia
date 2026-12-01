-- Prove2me | Theorems.hex_a8.hex_74.Thm_GreedyUniformity_mixedSpider_adj_center_inner
-- name    : GreedyUniformity.mixedSpider_adj_center_inner
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:55:35.721844+00:00
-- url     : https://prove2.me/theorems/a8741b80-b7f4-5d66-ac2c-5384157aa7fd
-- title:
--   Greedy Uniformity: mixed Spider adj center inner
-- statement:
--   The Greedy Uniformity construction uses the mixed Spider adj center inner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpider.lean#L31-L34
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpider.lean#L31-L34

module
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge
public import Definitions.hex_41.hex_94.Def_GreedyUniformity_MixedSpider
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity

theorem GreedyUniformity.mixedSpider_adj_center_inner
    {k l : ℕ} (i : Fin k) :
    (mixedSpider k l).Adj .center (.inner i) := by sorry
