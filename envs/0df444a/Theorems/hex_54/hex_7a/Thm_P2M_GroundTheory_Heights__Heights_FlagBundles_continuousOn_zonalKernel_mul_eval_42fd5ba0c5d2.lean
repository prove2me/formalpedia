-- Prove2me | Theorems.hex_54.hex_7a.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_continuousOn_zonalKernel_mul_eval_42fd5ba0c5d2
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_continuousOn_zonalKernel_mul_eval_42fd5ba0c5d2
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:41:48.915953+00:00
-- url     : https://prove2.me/theorems/547ae244-f3f3-4959-96ea-38682c5c83d0
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles continuous On zonal Kernel mul eval 42fd5ba0c5d2: P2 M Ground Theory Heights  Heights Flag Bundles continuous On zonal Kernel mul eval 42fd5ba0c5d2
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles continuous On zonal Kernel mul eval 42fd5ba0c5d2 construction uses the P2 M Ground Theory Heights  Heights Flag Bundles continuous On zonal Kernel mul eval 42fd5ba0c5d2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/ZonalPairingCalculus.lean#L88-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/ZonalPairingCalculus.lean#L88-L97

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_24.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_ZonalPairingCalculus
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
open Polynomial MeasureTheory Set
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_continuousOn_zonalKernel_mul_eval_42fd5ba0c5d2 {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (H : ℝ[X]) :
    ContinuousOn (fun y => zonalKernel x y * H.eval y) (Icc (-1) 1) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«continuousOn_zonalKernel_mul_eval» := P2M_GroundTheory_Heights__Heights_FlagBundles_continuousOn_zonalKernel_mul_eval_42fd5ba0c5d2
