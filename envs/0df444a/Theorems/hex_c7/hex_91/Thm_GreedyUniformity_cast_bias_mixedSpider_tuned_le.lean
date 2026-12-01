-- Prove2me | Theorems.hex_c7.hex_91.Thm_GreedyUniformity_cast_bias_mixedSpider_tuned_le
-- name    : GreedyUniformity.cast_bias_mixedSpider_tuned_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:40:47.22919+00:00
-- url     : https://prove2.me/theorems/c791f0b7-5b11-5292-8640-323f20674178
-- title:
--   Greedy Uniformity: cast bias mixed Spider tuned le
-- statement:
--   Real-valued form of the explicit estimate, after Cauchy-Schwarz.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderAsymptotic.lean#L274-L297
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderAsymptotic.lean#L274-L297

module
public import Definitions.hex_41.hex_a5.Def_GreedyUniformity_MixedSpiderMoments
public import Mathlib.Analysis.Asymptotics.Defs
public import Definitions.hex_bc.hex_06.Def_GreedyUniformity_MixedSpiderAsymptotic
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open GreedyUniformity

theorem GreedyUniformity.cast_bias_mixedSpider_tuned_le
    {k : ℕ} (hk : 0 < k) :
    ((bias (mixedSpider k (mixedSpiderTunedL k)) : ℚ) : ℝ) ≤
      (k : ℝ) / (2 ^ k : ℝ) ^ 3 +
        Real.sqrt (k : ℝ) / (2 ^ k : ℝ) ^ 2 := by sorry
