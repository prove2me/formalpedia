-- Prove2me | Theorems.hex_4c.hex_30.Thm_GlobalTheory_Shin_kills_iff_conv
-- name    : GlobalTheory.Shin.kills_iff_conv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:02:49.234488+00:00
-- url     : https://prove2.me/theorems/4c30fab2-a0f4-4915-b0c0-4c0126b033bd
-- title:
--   Shin: kills iff conv
-- statement:
--   The Shin construction uses the kills iff conv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsInCharacterIsotypicPartIffConvolution.lean#L51-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsInCharacterIsotypicPartIffConvolution.lean#L51-L115

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_02.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsInCharacterIsotypicPartSelfStatement
import Definitions.hex_84.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsInCharacterIsotypicPartIffConvolution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.Shin

theorem GlobalTheory.Shin.kills_iff_conv : ∀ (G : Type) [Group G] [Finite G] (φ Y : G → ℂ), IsChar ℂ ℂ Y →
    (Kills φ Y ↔ ∃ h : G → ℂ, ∀ x, φ x = ∑ᶠ y, Y y * h (y⁻¹ * x)) := by sorry
