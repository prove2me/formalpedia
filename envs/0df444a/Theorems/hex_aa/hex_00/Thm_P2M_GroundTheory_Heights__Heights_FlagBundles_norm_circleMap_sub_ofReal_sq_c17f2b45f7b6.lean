-- Prove2me | Theorems.hex_aa.hex_00.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_norm_circleMap_sub_ofReal_sq_c17f2b45f7b6
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_norm_circleMap_sub_ofReal_sq_c17f2b45f7b6
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:42:01.880483+00:00
-- url     : https://prove2.me/theorems/aa00e02f-3e03-41f5-b805-72f1c1eb0dba
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles norm circle Map sub of Real sq c17f2b45f7b6: P2 M Ground Theory Heights  Heights Flag Bundles norm circle Map sub of Real sq c17f2b45f7b6
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles norm circle Map sub of Real sq c17f2b45f7b6 construction uses the P2 M Ground Theory Heights  Heights Flag Bundles norm circle Map sub of Real sq c17f2b45f7b6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PZonalKernel.lean#L10-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PZonalKernel.lean#L10-L14

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_98.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PZonalKernel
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
open Real
open scoped InnerProductSpace

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_norm_circleMap_sub_ofReal_sq_c17f2b45f7b6 (r φ : ℝ) :
    ‖circleMap 0 1 φ - (r : ℂ)‖ ^ 2 = 1 + r ^ 2 - 2 * r * Real.cos φ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«norm_circleMap_sub_ofReal_sq» := P2M_GroundTheory_Heights__Heights_FlagBundles_norm_circleMap_sub_ofReal_sq_c17f2b45f7b6
