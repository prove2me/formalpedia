-- Prove2me | Theorems.hex_b9.hex_56.Thm_GreedyUniformity_cast_bias_mixedSpider_tuned_le_two_sqrt_div_four_pow
-- name    : GreedyUniformity.cast_bias_mixedSpider_tuned_le_two_sqrt_div_four_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:40:28.033209+00:00
-- url     : https://prove2.me/theorems/b956fac9-0ece-526d-b8cc-4ebc97653d1e
-- title:
--   Greedy Uniformity: cast bias mixed Spider tuned le two sqrt div four pow
-- statement:
--   Explicit bound implying b(T)=O(sqrt(k)/4^k).
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderAsymptotic.lean#L300-L342
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderAsymptotic.lean#L300-L342

module
public import Definitions.hex_41.hex_a5.Def_GreedyUniformity_MixedSpiderMoments
public import Mathlib.Analysis.Asymptotics.Defs
public import Definitions.hex_bc.hex_06.Def_GreedyUniformity_MixedSpiderAsymptotic
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open GreedyUniformity

theorem GreedyUniformity.cast_bias_mixedSpider_tuned_le_two_sqrt_div_four_pow
    {k : ℕ} (hk : 0 < k) :
    ((bias (mixedSpider k (mixedSpiderTunedL k)) : ℚ) : ℝ) ≤
      2 * Real.sqrt (k : ℝ) / (4 ^ k : ℝ) := by sorry
