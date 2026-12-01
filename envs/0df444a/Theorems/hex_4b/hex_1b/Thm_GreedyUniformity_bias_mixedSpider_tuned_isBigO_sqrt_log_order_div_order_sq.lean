-- Prove2me | Theorems.hex_4b.hex_1b.Thm_GreedyUniformity_bias_mixedSpider_tuned_isBigO_sqrt_log_order_div_order_sq
-- name    : GreedyUniformity.bias_mixedSpider_tuned_isBigO_sqrt_log_order_div_order_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:41:02.104213+00:00
-- url     : https://prove2.me/theorems/4b1bc63e-de9a-53e8-a211-eacff29aa0e0
-- title:
--   Greedy Uniformity: bias mixed Spider tuned is Big O sqrt log order div order sq
-- statement:
--   Frozen B3 reformulation along n_k=2^k+k+1.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderOrderAsymptotic.lean#L128-L166
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderOrderAsymptotic.lean#L128-L166

module
public import Definitions.hex_bc.hex_06.Def_GreedyUniformity_MixedSpiderAsymptotic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Definitions.hex_bb.hex_65.Def_GreedyUniformity_MixedSpiderOrderAsymptotic
set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity

theorem GreedyUniformity.bias_mixedSpider_tuned_isBigO_sqrt_log_order_div_order_sq :
    (fun k : ℕ =>
      ((bias (mixedSpider k (mixedSpiderTunedL k)) : ℚ) : ℝ)) =O[Filter.atTop]
      (fun k : ℕ =>
        Real.sqrt (Real.log (mixedSpiderTunedOrder k : ℝ)) /
          (mixedSpiderTunedOrder k : ℝ) ^ 2) := by sorry
