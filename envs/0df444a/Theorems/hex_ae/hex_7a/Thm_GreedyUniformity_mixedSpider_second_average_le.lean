-- Prove2me | Theorems.hex_ae.hex_7a.Thm_GreedyUniformity_mixedSpider_second_average_le
-- name    : GreedyUniformity.mixedSpider_second_average_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:40:25.999739+00:00
-- url     : https://prove2.me/theorems/ae7ac6a1-eb1c-5d50-b6da-69dc40cc6f99
-- title:
--   Greedy Uniformity: mixed Spider second average le
-- statement:
--   The Greedy Uniformity construction uses the mixed Spider second average le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderAsymptotic.lean#L167-L191
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderAsymptotic.lean#L167-L191

module
public import Definitions.hex_41.hex_a5.Def_GreedyUniformity_MixedSpiderMoments
public import Mathlib.Analysis.Asymptotics.Defs
public import Definitions.hex_bc.hex_06.Def_GreedyUniformity_MixedSpiderAsymptotic
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open GreedyUniformity

theorem GreedyUniformity.mixedSpider_second_average_le
    {k : ℕ} (hk : 0 < k) :
    binomialAverageQ k
        (fun j =>
          |mixedSpiderW k j| /
            (mixedSpiderA k *
              (mixedSpiderA k + mixedSpiderW k j))) ≤
      (2 / (2 ^ k : ℚ) ^ 2) *
        binomialAverageQ k (fun j => |mixedSpiderW k j|) := by sorry
