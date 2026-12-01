-- Prove2me | Theorems.hex_58.hex_47.Thm_GreedyUniformity_mixedSpiderCenterFormula_tuned_eq_average
-- name    : GreedyUniformity.mixedSpiderCenterFormula_tuned_eq_average
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:06:31.181467+00:00
-- url     : https://prove2.me/theorems/58479c18-2644-5123-ae22-f86b32c15199
-- title:
--   Greedy Uniformity: mixed Spider Center Formula tuned eq average
-- statement:
--   In tuned parameters, the centre closed form is E[1/(A+W)].
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderTuned.lean#L96-L109
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderTuned.lean#L96-L109

module
public import Definitions.hex_7b.hex_97.Def_GreedyUniformity_MixedSpiderFormula
public import Definitions.hex_86.hex_02.Def_GreedyUniformity_MixedSpiderTuned
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open GreedyUniformity

theorem GreedyUniformity.mixedSpiderCenterFormula_tuned_eq_average
    {k : ℕ} (hk : 0 < k) :
    mixedSpiderCenterFormula k (mixedSpiderTunedL k) =
      binomialAverageQ k
        (fun j => 1 / (mixedSpiderA k + mixedSpiderW k j)) := by sorry
