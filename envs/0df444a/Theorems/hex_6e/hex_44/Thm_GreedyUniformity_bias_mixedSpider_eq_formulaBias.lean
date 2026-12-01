-- Prove2me | Theorems.hex_6e.hex_44.Thm_GreedyUniformity_bias_mixedSpider_eq_formulaBias
-- name    : GreedyUniformity.bias_mixedSpider_eq_formulaBias
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:12:30.515344+00:00
-- url     : https://prove2.me/theorems/6e449021-0877-51ca-a2cb-0e36870f9aad
-- title:
--   Greedy Uniformity: bias mixed Spider eq formula Bias
-- statement:
--   B1+B2 identify the actual total-variation bias with the closed-form
--   mixed-spider expression.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderBias.lean#L36-L73
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderBias.lean#L36-L73

module
public import Definitions.hex_33.hex_b1.Def_GreedyUniformity_MixedSpiderProbability
public import Definitions.hex_a1.hex_aa.Def_GreedyUniformity_MixedSpiderBias
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open GreedyUniformity
variable {k l : ℕ}

theorem GreedyUniformity.bias_mixedSpider_eq_formulaBias
    (hl : 0 < l) :
    bias (mixedSpider k l) = mixedSpiderFormulaBias k l := by sorry
