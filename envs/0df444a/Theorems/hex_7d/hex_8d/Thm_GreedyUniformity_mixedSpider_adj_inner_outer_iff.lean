-- Prove2me | Theorems.hex_7d.hex_8d.Thm_GreedyUniformity_mixedSpider_adj_inner_outer_iff
-- name    : GreedyUniformity.mixedSpider_adj_inner_outer_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T18:55:47.015879+00:00
-- url     : https://prove2.me/theorems/7d8df7b6-60c8-5ee2-a3e0-f7b32ca7cd3c
-- title:
--   Greedy Uniformity: mixed Spider adj inner outer iff
-- statement:
--   The Greedy Uniformity construction uses the mixed Spider adj inner outer iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpider.lean#L42-L45
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpider.lean#L42-L45

module
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge
public import Definitions.hex_41.hex_94.Def_GreedyUniformity_MixedSpider
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity

theorem GreedyUniformity.mixedSpider_adj_inner_outer_iff
    {k l : ℕ} (i j : Fin k) :
    (mixedSpider k l).Adj (.inner i) (.outer j) ↔ i = j := by sorry
