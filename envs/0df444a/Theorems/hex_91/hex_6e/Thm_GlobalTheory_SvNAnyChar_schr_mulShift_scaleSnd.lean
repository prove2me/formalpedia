-- Prove2me | Theorems.hex_91.hex_6e.Thm_GlobalTheory_SvNAnyChar_schr_mulShift_scaleSnd
-- name    : GlobalTheory.SvNAnyChar.schr_mulShift_scaleSnd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T06:11:12.044558+00:00
-- url     : https://prove2.me/theorems/916e97d5-8601-5a68-825c-d5d9063887a7
-- title:
--   Sv NAny Char: schr mul Shift scale Snd
-- statement:
--   The Sv NAny Char construction uses the schr mul Shift scale Snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StoneVonNeumannSchwartzBruhatAnyCharacter.lean#L21-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StoneVonNeumannSchwartzBruhatAnyCharacter.lean#L21-L28

import Mathlib
import Definitions.hex_83.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StoneVonNeumannSchwartzBruhatTransverseLagrangiaStatement
import Definitions.hex_1e.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCharacterConductorExists
import Definitions.hex_0a.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StoneVonNeumannSchwartzBruhatAnyCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.SvNAnyChar

theorem GlobalTheory.SvNAnyChar.schr_mulShift_scaleSnd {k : Type} [Field k] [Invertible (2 : k)] {κ : Type} [Fintype κ]
    (ψ : AddChar k ℂ) {c : k} (hc : c ≠ 0) (w : (κ → k) × (κ → k)) (φ : (κ → k) → ℂ) :
    GlobalTheory.WeilM.schr (ψ.mulShift c) (scaleSnd c⁻¹ w) φ = GlobalTheory.WeilM.schr ψ w φ := by sorry
