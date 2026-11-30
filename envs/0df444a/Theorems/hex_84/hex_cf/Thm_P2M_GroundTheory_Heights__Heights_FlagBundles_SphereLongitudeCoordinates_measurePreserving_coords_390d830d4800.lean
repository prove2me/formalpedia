-- Prove2me | Theorems.hex_84.hex_cf.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_SphereLongitudeCoordinates_measurePreserving_coords_390d830d4800
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_SphereLongitudeCoordinates_measurePreserving_coords_390d830d4800
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:42:10.640846+00:00
-- url     : https://prove2.me/theorems/84cf83a1-8dca-4622-8aa8-b60f236ae64b
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles Sphere Longitude Coordinates measure Preserving coords 390d830d4800: P2 M Ground Theory Heights  Heights Flag Bundles Sphere Longitude Coordinates meas
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles Sphere Longitude Coordinates measure Preserving coords 390d830d4800 construction uses the P2 M Ground Theory Heights  Heights Flag Bundles Sphere Longitude Coordinates measure Preserving coords 390d830d4800 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PSphereLongitudeCoordinates.lean#L169-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PSphereLongitudeCoordinates.lean#L169-L177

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

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_SphereLongitudeCoordinates_measurePreserving_coords_390d830d4800 :
    MeasurePreserving (fun y : ℝ × (ℝ × ℝ) => (!₂[y.2.1, y.2.2, y.1] : E3)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«SphereLongitudeCoordinates».«measurePreserving_coords» := P2M_GroundTheory_Heights__Heights_FlagBundles_SphereLongitudeCoordinates_measurePreserving_coords_390d830d4800
