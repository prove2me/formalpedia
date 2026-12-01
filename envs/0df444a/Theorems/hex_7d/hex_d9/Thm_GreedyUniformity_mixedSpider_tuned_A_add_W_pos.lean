-- Prove2me | Theorems.hex_7d.hex_d9.Thm_GreedyUniformity_mixedSpider_tuned_A_add_W_pos
-- name    : GreedyUniformity.mixedSpider_tuned_A_add_W_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:07:22.375323+00:00
-- url     : https://prove2.me/theorems/7dd90c73-7506-5ff0-9e8e-b3885b051e33
-- title:
--   Greedy Uniformity: mixed Spider tuned A add W pos
-- statement:
--   The Greedy Uniformity construction uses the mixed Spider tuned A add W pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderBiasFormula.lean#L89-L93
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderBiasFormula.lean#L89-L93

module
public import Definitions.hex_f9.hex_d4.Def_GreedyUniformity_MixedSpiderCertificate
public import Definitions.hex_dd.hex_bc.Def_GreedyUniformity_MixedSpiderBiasFormula
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open GreedyUniformity

theorem GreedyUniformity.mixedSpider_tuned_A_add_W_pos
    {k j : ℕ} (hj : j ≤ k) :
    0 < mixedSpiderA k + mixedSpiderW k j := by sorry
