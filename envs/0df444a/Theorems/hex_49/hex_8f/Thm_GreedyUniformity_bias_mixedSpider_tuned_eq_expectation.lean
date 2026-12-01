-- Prove2me | Theorems.hex_49.hex_8f.Thm_GreedyUniformity_bias_mixedSpider_tuned_eq_expectation
-- name    : GreedyUniformity.bias_mixedSpider_tuned_eq_expectation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:13:35.547806+00:00
-- url     : https://prove2.me/theorems/498ffd1c-7beb-51f7-bc34-d86b60ca92f2
-- title:
--   Greedy Uniformity: bias mixed Spider tuned eq expectation
-- statement:
--   The exact frozen Stage-3 expectation identity, now for the actual
--   permutation-law bias of the tuned mixed spider.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderBias.lean#L77-L82
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderBias.lean#L77-L82

module
public import Definitions.hex_33.hex_b1.Def_GreedyUniformity_MixedSpiderProbability
public import Definitions.hex_a1.hex_aa.Def_GreedyUniformity_MixedSpiderBias
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open GreedyUniformity
variable {k l : ℕ}

theorem GreedyUniformity.bias_mixedSpider_tuned_eq_expectation
    {k : ℕ} (hk : 0 < k) :
    bias (mixedSpider k (mixedSpiderTunedL k)) =
      mixedSpiderTunedExpectation k := by sorry
