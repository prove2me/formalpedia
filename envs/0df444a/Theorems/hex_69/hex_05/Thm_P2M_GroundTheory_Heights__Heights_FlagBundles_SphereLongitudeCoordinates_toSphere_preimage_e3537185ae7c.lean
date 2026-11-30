-- Prove2me | Theorems.hex_69.hex_05.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_SphereLongitudeCoordinates_toSphere_preimage_e3537185ae7c
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_SphereLongitudeCoordinates_toSphere_preimage_e3537185ae7c
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:19:19.085262+00:00
-- url     : https://prove2.me/theorems/69057c9d-0390-429f-bdc7-093ad20f2c22
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles Sphere Longitude Coordinates to Sphere preimage e3537185ae7c: P2 M Ground Theory Heights  Heights Flag Bundles Sphere Longitude Coordinates to Sphere p
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles Sphere Longitude Coordinates to Sphere preimage e3537185ae7c construction uses the P2 M Ground Theory Heights  Heights Flag Bundles Sphere Longitude Coordinates to Sphere preimage e3537185ae7c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PSphereLongitudeCoordinates.lean#L270-L294
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PSphereLongitudeCoordinates.lean#L270-L294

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

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_SphereLongitudeCoordinates_toSphere_preimage_e3537185ae7c {s : Set E3} (hs : MeasurableSet s) :
    (volume : Measure E3).toSphere ((↑) ⁻¹' s) =
      ∫⁻ φ in Ioc 0 (2 * Real.pi), ∫⁻ c in Icc (-1 : ℝ) 1, s.indicator 1 (spherePoint c φ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«SphereLongitudeCoordinates».«toSphere_preimage» := P2M_GroundTheory_Heights__Heights_FlagBundles_SphereLongitudeCoordinates_toSphere_preimage_e3537185ae7c
