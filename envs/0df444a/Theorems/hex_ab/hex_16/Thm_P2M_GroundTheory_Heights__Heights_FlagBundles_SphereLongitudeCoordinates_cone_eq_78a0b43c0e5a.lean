-- Prove2me | Theorems.hex_ab.hex_16.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_SphereLongitudeCoordinates_cone_eq_78a0b43c0e5a
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_SphereLongitudeCoordinates_cone_eq_78a0b43c0e5a
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:41:33.154306+00:00
-- url     : https://prove2.me/theorems/ab16f920-db01-5a71-b643-dc183a02b452
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles Sphere Longitude Coordinates cone eq 78a0b43c0e5a: P2 M Ground Theory Heights  Heights Flag Bundles Sphere Longitude Coordinates cone eq 78a0b43c0e5a
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles Sphere Longitude Coordinates cone eq 78a0b43c0e5a construction uses the P2 M Ground Theory Heights  Heights Flag Bundles Sphere Longitude Coordinates cone eq 78a0b43c0e5a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PSphereLongitudeCoordinates.lean#L250-L264
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PSphereLongitudeCoordinates.lean#L250-L264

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

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_SphereLongitudeCoordinates_cone_eq_78a0b43c0e5a (s : Set E3) :
    Ioo (0 : ℝ) 1 • ((↑) '' ((↑) ⁻¹' s : Set Sphere2) : Set E3) =
      {x : E3 | 0 < ‖x‖ ∧ ‖x‖ < 1 ∧ ‖x‖⁻¹ • x ∈ s} := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«SphereLongitudeCoordinates».«cone_eq» := P2M_GroundTheory_Heights__Heights_FlagBundles_SphereLongitudeCoordinates_cone_eq_78a0b43c0e5a
