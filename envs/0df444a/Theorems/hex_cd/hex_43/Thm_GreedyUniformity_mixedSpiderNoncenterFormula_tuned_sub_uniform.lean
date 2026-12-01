-- Prove2me | Theorems.hex_cd.hex_43.Thm_GreedyUniformity_mixedSpiderNoncenterFormula_tuned_sub_uniform
-- name    : GreedyUniformity.mixedSpiderNoncenterFormula_tuned_sub_uniform
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:06:31.121201+00:00
-- url     : https://prove2.me/theorems/cd431fb4-d79a-5f7d-908f-ba032aaa4b93
-- title:
--   Greedy Uniformity: mixed Spider Noncenter Formula tuned sub uniform
-- statement:
--   Frozen equation (7.1): the deviation of a type-j non-centre formula from
--   the uniform mass 1/A is W/(N*A*(A+W)).
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderTuned.lean#L113-L137
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderTuned.lean#L113-L137

module
public import Definitions.hex_7b.hex_97.Def_GreedyUniformity_MixedSpiderFormula
public import Definitions.hex_86.hex_02.Def_GreedyUniformity_MixedSpiderTuned
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open GreedyUniformity

theorem GreedyUniformity.mixedSpiderNoncenterFormula_tuned_sub_uniform
    {k j : ℕ} (hk : 0 < k) (hj : j ≤ k) :
    mixedSpiderNoncenterFormula k (mixedSpiderTunedL k) j -
        1 / mixedSpiderA k =
      mixedSpiderW k j /
        ((2 ^ k : ℚ) * mixedSpiderA k *
          (mixedSpiderA k + mixedSpiderW k j)) := by sorry
