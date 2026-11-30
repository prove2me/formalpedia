-- Prove2me | Theorems.hex_6d.hex_a2.Thm_GlobalTheory_Shin_isChar_conj_eq
-- name    : GlobalTheory.Shin.isChar_conj_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:51:31.389732+00:00
-- url     : https://prove2.me/theorems/6da2acc5-0e86-4637-8a51-7cee3e67c05c
-- title:
--   Shin: is Char conj eq
-- statement:
--   The Shin construction uses the is Char conj eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsInCharacterIsotypicPartIffConvolution.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsInCharacterIsotypicPartIffConvolution.lean#L11-L14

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

theorem GlobalTheory.Shin.isChar_conj_eq {G : Type} [Group G] {Y : G → ℂ} (hY : IsChar ℂ ℂ Y) (g z : G) :
    Y (z * g * z⁻¹) = Y g := by sorry
