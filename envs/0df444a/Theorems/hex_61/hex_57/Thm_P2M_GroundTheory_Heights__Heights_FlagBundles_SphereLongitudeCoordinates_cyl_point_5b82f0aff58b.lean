-- Prove2me | Theorems.hex_61.hex_57.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_SphereLongitudeCoordinates_cyl_point_5b82f0aff58b
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_SphereLongitudeCoordinates_cyl_point_5b82f0aff58b
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:42:01.954633+00:00
-- url     : https://prove2.me/theorems/6157d853-aa7f-4c4e-bac0-794ae4874450
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles Sphere Longitude Coordinates cyl point 5b82f0aff58b: P2 M Ground Theory Heights  Heights Flag Bundles Sphere Longitude Coordinates cyl point 5b82f0aff5
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles Sphere Longitude Coordinates cyl point 5b82f0aff58b construction uses the P2 M Ground Theory Heights  Heights Flag Bundles Sphere Longitude Coordinates cyl point 5b82f0aff58b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PSphereLongitudeCoordinates.lean#L18-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PSphereLongitudeCoordinates.lean#L18-L33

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

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_SphereLongitudeCoordinates_cyl_point_5b82f0aff58b {ρ : ℝ} (hρ : 0 < ρ) (φ z : ℝ) :
    ‖(!₂[ρ * Real.cos φ, ρ * Real.sin φ, z] : E3)‖ = Real.sqrt (ρ ^ 2 + z ^ 2) ∧
    (Real.sqrt (ρ ^ 2 + z ^ 2))⁻¹ • (!₂[ρ * Real.cos φ, ρ * Real.sin φ, z] : E3) =
      spherePoint (z / Real.sqrt (ρ ^ 2 + z ^ 2)) φ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«SphereLongitudeCoordinates».«cyl_point» := P2M_GroundTheory_Heights__Heights_FlagBundles_SphereLongitudeCoordinates_cyl_point_5b82f0aff58b
