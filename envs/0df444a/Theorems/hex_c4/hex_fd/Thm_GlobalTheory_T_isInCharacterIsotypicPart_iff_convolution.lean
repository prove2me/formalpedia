-- Prove2me | Theorems.hex_c4.hex_fd.Thm_GlobalTheory_T_isInCharacterIsotypicPart_iff_convolution
-- name    : GlobalTheory.T.isInCharacterIsotypicPart_iff_convolution
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:02:52.88893+00:00
-- url     : https://prove2.me/theorems/c4fd79e6-4744-4c41-a469-d8a4606694b5
-- title:
--   T: is In Character Isotypic Part iff convolution
-- statement:
--   The T construction uses the is In Character Isotypic Part iff convolution property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsInCharacterIsotypicPartIffConvolutionStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsInCharacterIsotypicPartIffConvolutionStatement.lean#L7-L8

import Mathlib
import Definitions.hex_84.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsInCharacterIsotypicPartIffConvolution
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_b3.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsInCharacterIsotypicPartIffConvolutionStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isInCharacterIsotypicPart_iff_convolution : ∀ (G : Type) [Group G] [Finite G] (φ Y : G → ℂ), IsChar ℂ ℂ Y → (Kills φ Y ↔ ∃ h : G → ℂ, ∀ x, φ x = ∑ᶠ y, Y y * h (y⁻¹ * x)) := by sorry
