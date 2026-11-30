-- Prove2me | Theorems.hex_d2.hex_59.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_quotient_norm_eq_norm_sub_starProjection_9878a3736b6f
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_quotient_norm_eq_norm_sub_starProjection_9878a3736b6f
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:42:09.937428+00:00
-- url     : https://prove2.me/theorems/d2597eb0-ee66-5940-a7c3-e8029c4a6ec0
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles quotient norm eq norm sub star Projection 9878a3736b6f: P2 M Ground Theory Heights  Heights Flag Bundles quotient norm eq norm sub star Projection 9878
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles quotient norm eq norm sub star Projection 9878a3736b6f construction uses the P2 M Ground Theory Heights  Heights Flag Bundles quotient norm eq norm sub star Projection 9878a3736b6f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PSectionNormLog.lean#L11-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PSectionNormLog.lean#L11-L18

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_1f.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PSectionNormLog
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open scoped InnerProductSpace ComplexConjugate
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_quotient_norm_eq_norm_sub_starProjection_9878a3736b6f {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (U : Submodule ℂ E) [U.HasOrthogonalProjection] (x : E) :
    ‖(Submodule.Quotient.mk x : E ⧸ U)‖ = ‖x - U.starProjection x‖ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«quotient_norm_eq_norm_sub_starProjection» := P2M_GroundTheory_Heights__Heights_FlagBundles_quotient_norm_eq_norm_sub_starProjection_9878a3736b6f
