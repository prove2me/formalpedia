-- Prove2me | Theorems.hex_6e.hex_13.Thm_GreedyUniformity_mixedSpiderCenterSet_maximal
-- name    : GreedyUniformity.mixedSpiderCenterSet_maximal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:05:31.817138+00:00
-- url     : https://prove2.me/theorems/6e138e4f-97c2-5afe-bfa0-9f92ad29db6a
-- title:
--   Greedy Uniformity: mixed Spider Center Set maximal
-- statement:
--   The Greedy Uniformity construction uses the mixed Spider Center Set maximal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderMIS.lean#L97-L109
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderMIS.lean#L97-L109

module
public import Definitions.hex_41.hex_94.Def_GreedyUniformity_MixedSpider
public import Definitions.hex_dd.hex_bd.Def_GreedyUniformity_MixedSpiderMIS
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
open MixedSpiderVertex
variable {k l : ℕ}

theorem GreedyUniformity.mixedSpiderCenterSet_maximal :
    IsMaximalIndependent (mixedSpider k l) (mixedSpiderCenterSet k l) := by sorry
