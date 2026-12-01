-- Prove2me | Theorems.hex_7a.hex_39.Thm_GreedyUniformity_abs_mixedSpiderNoncenterFormula_tuned_sub_uniform
-- name    : GreedyUniformity.abs_mixedSpiderNoncenterFormula_tuned_sub_uniform
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T19:08:10.317017+00:00
-- url     : https://prove2.me/theorems/7a399c13-b7fb-53c5-9a71-e53d81bd93db
-- title:
--   Greedy Uniformity: abs mixed Spider Noncenter Formula tuned sub uniform
-- statement:
--   Pointwise absolute deviation of a tuned type-j non-centre closed form.
--
--   Source: https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderBiasFormula.lean#L164-L182
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderBiasFormula.lean#L164-L182

module
public import Definitions.hex_f9.hex_d4.Def_GreedyUniformity_MixedSpiderCertificate
public import Definitions.hex_dd.hex_bc.Def_GreedyUniformity_MixedSpiderBiasFormula
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open GreedyUniformity

theorem GreedyUniformity.abs_mixedSpiderNoncenterFormula_tuned_sub_uniform
    {k j : ℕ} (hk : 0 < k) (hj : j ≤ k) :
    |mixedSpiderNoncenterFormula k (mixedSpiderTunedL k) j -
        mixedSpiderUniformMass k| =
      (1 / (2 ^ k : ℚ)) *
        (|mixedSpiderW k j| /
          (mixedSpiderA k *
            (mixedSpiderA k + mixedSpiderW k j))) := by sorry
