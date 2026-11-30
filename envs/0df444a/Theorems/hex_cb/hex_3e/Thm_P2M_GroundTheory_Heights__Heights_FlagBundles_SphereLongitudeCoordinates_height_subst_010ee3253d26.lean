-- Prove2me | Theorems.hex_cb.hex_3e.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_SphereLongitudeCoordinates_height_subst_010ee3253d26
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_SphereLongitudeCoordinates_height_subst_010ee3253d26
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:42:07.815175+00:00
-- url     : https://prove2.me/theorems/cb3e4380-7cb3-5ad7-b76b-3b43237b37d8
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles Sphere Longitude Coordinates height subst 010ee3253d26: P2 M Ground Theory Heights  Heights Flag Bundles Sphere Longitude Coordinates height subst 010e
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles Sphere Longitude Coordinates height subst 010ee3253d26 construction uses the P2 M Ground Theory Heights  Heights Flag Bundles Sphere Longitude Coordinates height subst 010ee3253d26 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PSphereLongitudeCoordinates.lean#L35-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PSphereLongitudeCoordinates.lean#L35-L102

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

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_SphereLongitudeCoordinates_height_subst_010ee3253d26 {ρ : ℝ} (hρ : 0 < ρ) (g : ℝ → ℝ≥0∞) :
    ∫⁻ z, (if ρ ^ 2 + z ^ 2 < 1 then g (z / Real.sqrt (ρ ^ 2 + z ^ 2)) else 0) =
      ∫⁻ c in Ioo (-1 : ℝ) 1, ENNReal.ofReal (ρ / Real.sqrt (1 - c ^ 2) ^ 3) *
        (if ρ ^ 2 < 1 - c ^ 2 then g c else 0) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«SphereLongitudeCoordinates».«height_subst» := P2M_GroundTheory_Heights__Heights_FlagBundles_SphereLongitudeCoordinates_height_subst_010ee3253d26
