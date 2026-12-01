-- Prove2me | Theorems.hex_62.hex_b0.Thm_GreedyUniformity_bias_mixedSpider_tuned_isBigO
-- name    : GreedyUniformity.bias_mixedSpider_tuned_isBigO
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:40:48.748551+00:00
-- url     : https://prove2.me/theorems/62b05380-0951-5213-9d4c-b41913c170db
-- title:
--   Greedy Uniformity: bias mixed Spider tuned is Big O
-- statement:
--   Frozen B3 first asymptotic conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderAsymptotic.lean#L345-L364
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderAsymptotic.lean#L345-L364

module
public import Definitions.hex_41.hex_a5.Def_GreedyUniformity_MixedSpiderMoments
public import Mathlib.Analysis.Asymptotics.Defs
public import Definitions.hex_bc.hex_06.Def_GreedyUniformity_MixedSpiderAsymptotic
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open GreedyUniformity

theorem GreedyUniformity.bias_mixedSpider_tuned_isBigO :
    (fun k : ℕ =>
      ((bias (mixedSpider k (mixedSpiderTunedL k)) : ℚ) : ℝ)) =O[Filter.atTop]
      (fun k : ℕ => Real.sqrt (k : ℝ) / (4 ^ k : ℝ)) := by sorry
