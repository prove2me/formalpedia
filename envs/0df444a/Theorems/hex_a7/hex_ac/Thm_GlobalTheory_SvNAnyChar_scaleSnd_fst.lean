-- Prove2me | Theorems.hex_a7.hex_ac.Thm_GlobalTheory_SvNAnyChar_scaleSnd_fst
-- name    : GlobalTheory.SvNAnyChar.scaleSnd_fst
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T05:47:32.460689+00:00
-- url     : https://prove2.me/theorems/a7aca944-1eb5-5b5c-8650-8437262a7c10
-- title:
--   Sv NAny Char: scale Snd fst
-- statement:
--   The Sv NAny Char construction uses the scale Snd fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StoneVonNeumannSchwartzBruhatAnyCharacter.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StoneVonNeumannSchwartzBruhatAnyCharacter.lean#L15-L16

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

theorem GlobalTheory.SvNAnyChar.scaleSnd_fst {k : Type} [Field k] {κ : Type} (c : k) (w : (κ → k) × (κ → k)) :
    (scaleSnd c w).1 = w.1 := by sorry

attribute [defeq] GlobalTheory.SvNAnyChar.scaleSnd_fst
