-- Prove2me | Theorems.hex_7a.hex_c7.Thm_GreedyUniformity_mixedSpider_uniform_denominator
-- name    : GreedyUniformity.mixedSpider_uniform_denominator
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:12:21.876919+00:00
-- url     : https://prove2.me/theorems/7ac7ce8b-c570-5055-b7ea-5f1130c6b64a
-- title:
--   Greedy Uniformity: mixed Spider uniform denominator
-- statement:
--   The Greedy Uniformity construction uses the mixed Spider uniform denominator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderBias.lean#L27-L32
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderBias.lean#L27-L32

module
public import Definitions.hex_33.hex_b1.Def_GreedyUniformity_MixedSpiderProbability
public import Definitions.hex_a1.hex_aa.Def_GreedyUniformity_MixedSpiderBias
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open GreedyUniformity
variable {k l : ℕ}

theorem GreedyUniformity.mixedSpider_uniform_denominator
    (hl : 0 < l) :
    1 / ((maximalIndependentSets (mixedSpider k l)).card : ℚ) =
      mixedSpiderUniformMass k := by sorry
