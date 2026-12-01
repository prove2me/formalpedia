-- Prove2me | Theorems.hex_80.hex_fa.Thm_GreedyUniformity_mixedSpider_tuned_vertex_card
-- name    : GreedyUniformity.mixedSpider_tuned_vertex_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:41:01.513936+00:00
-- url     : https://prove2.me/theorems/80fa0f35-8bac-5cad-b325-b08badd1eb24
-- title:
--   Greedy Uniformity: mixed Spider tuned vertex card
-- statement:
--   The Greedy Uniformity construction uses the mixed Spider tuned vertex card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderOrderAsymptotic.lean#L14-L20
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderOrderAsymptotic.lean#L14-L20

module
public import Definitions.hex_bc.hex_06.Def_GreedyUniformity_MixedSpiderAsymptotic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Definitions.hex_bb.hex_65.Def_GreedyUniformity_MixedSpiderOrderAsymptotic
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity

theorem GreedyUniformity.mixedSpider_tuned_vertex_card (k : ℕ) :
    Fintype.card (MixedSpiderVertex k (mixedSpiderTunedL k)) =
      mixedSpiderTunedOrder k := by sorry
