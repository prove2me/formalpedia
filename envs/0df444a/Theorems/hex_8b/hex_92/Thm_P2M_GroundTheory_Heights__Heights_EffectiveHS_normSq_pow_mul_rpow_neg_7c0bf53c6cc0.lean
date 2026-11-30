-- Prove2me | Theorems.hex_8b.hex_92.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_normSq_pow_mul_rpow_neg_7c0bf53c6cc0
-- name    : P2M_GroundTheory_Heights__Heights_EffectiveHS_normSq_pow_mul_rpow_neg_7c0bf53c6cc0
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:00:00.714518+00:00
-- url     : https://prove2.me/theorems/8b924163-8985-469d-a0bf-aede77e5e253
-- title:
--   P2 M Ground Theory Heights  Heights Effective HS norm Sq pow mul rpow neg 7c0bf53c6cc0: P2 M Ground Theory Heights  Heights Effective HS norm Sq pow mul rpow neg 7c0bf53c6cc0
-- statement:
--   The P2 M Ground Theory Heights  Heights Effective HS norm Sq pow mul rpow neg 7c0bf53c6cc0 construction uses the P2 M Ground Theory Heights  Heights Effective HS norm Sq pow mul rpow neg 7c0bf53c6cc0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDivisionDimOne.lean#L14-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDivisionDimOne.lean#L14-L20

import Mathlib
import Definitions.hex_2c.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_DivisionNearS
import Definitions.hex_bb.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_DivisionDimOne
import Definitions.hex_eb.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_DivisionDimOneQuot
import Definitions.hex_ea.hex_8a.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDivisionDimOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open MeasureTheory Set ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GroundTheory.Heights₂.Heights.HilbertSamuel
open scoped ENNReal
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_EffectiveHS_normSq_pow_mul_rpow_neg_7c0bf53c6cc0 (a b : ℂ) (ha : a ≠ 0) (n : ℕ) :
    ‖a ^ n * b‖ ^ 2 * (‖a‖ ^ 2) ^ (-(n : ℝ)) = ‖b‖ ^ 2 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«EffectiveHS».«normSq_pow_mul_rpow_neg» := P2M_GroundTheory_Heights__Heights_EffectiveHS_normSq_pow_mul_rpow_neg_7c0bf53c6cc0
