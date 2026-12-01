-- Prove2me | Theorems.hex_bb.hex_b5.Thm_GreedyUniformity_mixedSpiderVertex_card
-- name    : GreedyUniformity.mixedSpiderVertex_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:00:12.450513+00:00
-- url     : https://prove2.me/theorems/bbb5c57a-f275-5299-8315-2c1542ca8d0d
-- title:
--   Greedy Uniformity: mixed Spider Vertex card
-- statement:
--   The Greedy Uniformity construction uses the mixed Spider Vertex card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpider.lean#L102-L110
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpider.lean#L102-L110

module
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge
public import Definitions.hex_41.hex_94.Def_GreedyUniformity_MixedSpider
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity

theorem GreedyUniformity.mixedSpiderVertex_card (k l : ℕ) :
    Fintype.card (MixedSpiderVertex k l) = 2 * k + l + 1 := by sorry
