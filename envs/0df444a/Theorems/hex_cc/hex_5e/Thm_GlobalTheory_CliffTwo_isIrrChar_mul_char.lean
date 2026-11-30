-- Prove2me | Theorems.hex_cc.hex_5e.Thm_GlobalTheory_CliffTwo_isIrrChar_mul_char
-- name    : GlobalTheory.CliffTwo.isIrrChar_mul_char
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:22:29.063794+00:00
-- url     : https://prove2.me/theorems/cc5e9835-74fa-4dd2-aa44-bd4a3324255b
-- title:
--   Cliff Two: is Irr Char mul char
-- statement:
--   The Cliff Two construction uses the is Irr Char mul char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemidirectCosetPairingEqZeroOrTwist.lean#L34-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemidirectCosetPairingEqZeroOrTwist.lean#L34-L40

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_59.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierSumsCosetsSemidirectCyclic
import Definitions.hex_b1.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_FiniteGroupFunctionPairingEqZeroOfDistinctIrredu
import Definitions.hex_ed.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_StarVirtualCharacterEqApplyInv
import Definitions.hex_ba.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemidirectCosetPairingEqZeroOrTwist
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
open GlobalTheory GlobalTheory.CliffTwo

theorem GlobalTheory.CliffTwo.isIrrChar_mul_char {H : Type} [Group H] {χ : H → ℂ} (hχ : IsIrrChar ℂ ℂ χ) (ν : H →* ℂˣ) :
    IsIrrChar ℂ ℂ (fun x => χ x * ((ν x : ℂˣ) : ℂ)) := by sorry
