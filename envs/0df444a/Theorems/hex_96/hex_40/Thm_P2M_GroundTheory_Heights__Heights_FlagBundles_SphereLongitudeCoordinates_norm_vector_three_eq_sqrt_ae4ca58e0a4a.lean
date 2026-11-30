-- Prove2me | Theorems.hex_96.hex_40.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_SphereLongitudeCoordinates_norm_vector_three_eq_sqrt_ae4ca58e0a4a
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_SphereLongitudeCoordinates_norm_vector_three_eq_sqrt_ae4ca58e0a4a
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:42:45.450517+00:00
-- url     : https://prove2.me/theorems/96407f7a-4fac-5636-9ebd-9a0dd69d348c
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles Sphere Longitude Coordinates norm vector three eq sqrt ae4ca58e0a4a: P2 M Ground Theory Heights  Heights Flag Bundles Sphere Longitude Coordinates norm
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles Sphere Longitude Coordinates norm vector three eq sqrt ae4ca58e0a4a construction uses the P2 M Ground Theory Heights  Heights Flag Bundles Sphere Longitude Coordinates norm vector three eq sqrt ae4ca58e0a4a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PSphereLongitudeCoordinates.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PSphereLongitudeCoordinates.lean#L13-L16

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_aa.hex_02.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_StatementsSphereLongitude
import Definitions.hex_03.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PSphereLongitudeCoordinates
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
open MeasureTheory Set
open scoped ENNReal Pointwise
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_SphereLongitudeCoordinates_norm_vector_three_eq_sqrt_ae4ca58e0a4a (u v w : ℝ) :
    ‖(!₂[u, v, w] : E3)‖ = Real.sqrt (u ^ 2 + v ^ 2 + w ^ 2) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«SphereLongitudeCoordinates».«norm_vector_three_eq_sqrt» := P2M_GroundTheory_Heights__Heights_FlagBundles_SphereLongitudeCoordinates_norm_vector_three_eq_sqrt_ae4ca58e0a4a
