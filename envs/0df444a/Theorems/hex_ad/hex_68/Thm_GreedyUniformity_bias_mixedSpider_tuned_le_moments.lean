-- Prove2me | Theorems.hex_ad.hex_68.Thm_GreedyUniformity_bias_mixedSpider_tuned_le_moments
-- name    : GreedyUniformity.bias_mixedSpider_tuned_le_moments
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:40:27.977284+00:00
-- url     : https://prove2.me/theorems/ad6862da-da05-5839-a9b0-5e1d8f9ee949
-- title:
--   Greedy Uniformity: bias mixed Spider tuned le moments
-- statement:
--   Explicit rational precursor to the sparse-family asymptotic estimate.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderAsymptotic.lean#L194-L271
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderAsymptotic.lean#L194-L271

module
public import Definitions.hex_41.hex_a5.Def_GreedyUniformity_MixedSpiderMoments
public import Mathlib.Analysis.Asymptotics.Defs
public import Definitions.hex_bc.hex_06.Def_GreedyUniformity_MixedSpiderAsymptotic
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open GreedyUniformity

theorem GreedyUniformity.bias_mixedSpider_tuned_le_moments
    {k : ℕ} (hk : 0 < k) :
    bias (mixedSpider k (mixedSpiderTunedL k)) ≤
      (k : ℚ) / (2 ^ k : ℚ) ^ 3 +
        binomialAverageQ k (fun j => |mixedSpiderW k j|) /
          (2 ^ k : ℚ) ^ 2 := by sorry
