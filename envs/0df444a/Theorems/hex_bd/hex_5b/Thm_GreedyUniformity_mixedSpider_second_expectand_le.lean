-- Prove2me | Theorems.hex_bd.hex_5b.Thm_GreedyUniformity_mixedSpider_second_expectand_le
-- name    : GreedyUniformity.mixedSpider_second_expectand_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:40:27.98616+00:00
-- url     : https://prove2.me/theorems/bd5b2c9d-003b-56d2-8609-fc4b1ddee691
-- title:
--   Greedy Uniformity: mixed Spider second expectand le
-- statement:
--   The Greedy Uniformity construction uses the mixed Spider second expectand le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderAsymptotic.lean#L83-L123
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderAsymptotic.lean#L83-L123

module
public import Definitions.hex_41.hex_a5.Def_GreedyUniformity_MixedSpiderMoments
public import Mathlib.Analysis.Asymptotics.Defs
public import Definitions.hex_bc.hex_06.Def_GreedyUniformity_MixedSpiderAsymptotic
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open GreedyUniformity

theorem GreedyUniformity.mixedSpider_second_expectand_le
    {k j : ℕ} (hk : 0 < k) (hj : j ≤ k) :
    |mixedSpiderW k j| /
        (mixedSpiderA k *
          (mixedSpiderA k + mixedSpiderW k j)) ≤
      2 * |mixedSpiderW k j| / (2 ^ k : ℚ) ^ 2 := by sorry
