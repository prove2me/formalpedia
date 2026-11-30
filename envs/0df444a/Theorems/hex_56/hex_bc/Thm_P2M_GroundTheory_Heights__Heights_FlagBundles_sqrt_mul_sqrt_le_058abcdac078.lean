-- Prove2me | Theorems.hex_56.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_sqrt_mul_sqrt_le_058abcdac078
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_sqrt_mul_sqrt_le_058abcdac078
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:21:23.085669+00:00
-- url     : https://prove2.me/theorems/56bca942-e194-46b0-9572-287d0ebd1b17
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles sqrt mul sqrt le 058abcdac078: P2 M Ground Theory Heights  Heights Flag Bundles sqrt mul sqrt le 058abcdac078
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles sqrt mul sqrt le 058abcdac078 construction uses the P2 M Ground Theory Heights  Heights Flag Bundles sqrt mul sqrt le 058abcdac078 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PZonalHeightReduction.lean#L31-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PZonalHeightReduction.lean#L31-L58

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

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_sqrt_mul_sqrt_le_058abcdac078 {c₁ c₂ : ℝ} (h₁ : c₁ ∈ Icc (-1 : ℝ) 1) (h₂ : c₂ ∈ Icc (-1 : ℝ) 1) :
    0 ≤ Real.sqrt (1 - c₁ ^ 2) * Real.sqrt (1 - c₂ ^ 2) ∧
    Real.sqrt (1 - c₁ ^ 2) * Real.sqrt (1 - c₂ ^ 2) ≤ 1 - c₁ * c₂ ∧
    Real.sqrt (1 - c₁ ^ 2) * Real.sqrt (1 - c₂ ^ 2) ≤ 1 + c₁ * c₂ ∧
    (c₁ ≠ c₂ → Real.sqrt (1 - c₁ ^ 2) * Real.sqrt (1 - c₂ ^ 2) < 1 - c₁ * c₂) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«sqrt_mul_sqrt_le» := P2M_GroundTheory_Heights__Heights_FlagBundles_sqrt_mul_sqrt_le_058abcdac078
