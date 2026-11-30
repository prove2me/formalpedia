-- Prove2me | Theorems.hex_b4.hex_57.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_integral_longitude_bc5922aa7990
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_integral_longitude_bc5922aa7990
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:42:43.377239+00:00
-- url     : https://prove2.me/theorems/b457f68d-39d3-4cdd-999d-309ea826064b
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles integral longitude bc5922aa7990: P2 M Ground Theory Heights  Heights Flag Bundles integral longitude bc5922aa7990
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles integral longitude bc5922aa7990 construction uses the P2 M Ground Theory Heights  Heights Flag Bundles integral longitude bc5922aa7990 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PZonalHeightReduction.lean#L85-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PZonalHeightReduction.lean#L85-L108

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_aa.hex_02.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_StatementsSphereLongitude
import Definitions.hex_5c.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_StatementsZonalReduction
import Definitions.hex_57.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PZonalHeightReduction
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
open scoped InnerProductSpace
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_integral_longitude_bc5922aa7990 (hK : ZonalKernel.Statement) {c₁ c₂ : ℝ} (h₁ : c₁ ∈ Icc (-1 : ℝ) 1)
    (h₂ : c₂ ∈ Icc (-1 : ℝ) 1) (hne : c₁ ≠ c₂) (φ₁ : ℝ) :
    IntegrableOn (fun φ₂ => kernelL ⟪spherePoint c₁ φ₁, spherePoint c₂ φ₂⟫_ℝ)
        (Ioc 0 (2 * Real.pi)) ∧
      ∫ φ₂ in Ioc 0 (2 * Real.pi), kernelL ⟪spherePoint c₁ φ₁, spherePoint c₂ φ₂⟫_ℝ =
        2 * Real.pi * zonalKernel c₁ c₂ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«integral_longitude» := P2M_GroundTheory_Heights__Heights_FlagBundles_integral_longitude_bc5922aa7990
