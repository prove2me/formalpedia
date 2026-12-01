-- Prove2me | Theorems.hex_8f.hex_2d.Thm_GreedyUniformity_mixedSpider_first_average_le
-- name    : GreedyUniformity.mixedSpider_first_average_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:40:30.271832+00:00
-- url     : https://prove2.me/theorems/8f2deb9b-3a9d-5e36-997e-c16b3bf4448d
-- title:
--   Greedy Uniformity: mixed Spider first average le
-- statement:
--   The Greedy Uniformity construction uses the mixed Spider first average le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderAsymptotic.lean#L139-L165
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderAsymptotic.lean#L139-L165

module
public import Definitions.hex_41.hex_a5.Def_GreedyUniformity_MixedSpiderMoments
public import Mathlib.Analysis.Asymptotics.Defs
public import Definitions.hex_bc.hex_06.Def_GreedyUniformity_MixedSpiderAsymptotic
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open GreedyUniformity

theorem GreedyUniformity.mixedSpider_first_average_le
    {k : ℕ} (hk : 0 < k) :
    binomialAverageQ k
        (fun j =>
          mixedSpiderW k j ^ 2 /
            (mixedSpiderA k ^ 2 *
              (mixedSpiderA k + mixedSpiderW k j))) ≤
      2 * (k : ℚ) / (2 ^ k : ℚ) ^ 3 := by sorry
