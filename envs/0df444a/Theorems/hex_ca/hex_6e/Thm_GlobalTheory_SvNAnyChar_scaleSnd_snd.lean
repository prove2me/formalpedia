-- Prove2me | Theorems.hex_ca.hex_6e.Thm_GlobalTheory_SvNAnyChar_scaleSnd_snd
-- name    : GlobalTheory.SvNAnyChar.scaleSnd_snd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T05:49:42.756559+00:00
-- url     : https://prove2.me/theorems/ca6ed2b6-d6d4-59a8-839a-826255c17b30
-- title:
--   Sv NAny Char: scale Snd snd
-- statement:
--   The Sv NAny Char construction uses the scale Snd snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StoneVonNeumannSchwartzBruhatAnyCharacter.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StoneVonNeumannSchwartzBruhatAnyCharacter.lean#L18-L19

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

theorem GlobalTheory.SvNAnyChar.scaleSnd_snd {k : Type} [Field k] {κ : Type} (c : k) (w : (κ → k) × (κ → k)) :
    (scaleSnd c w).2 = c • w.2 := by sorry

attribute [defeq] GlobalTheory.SvNAnyChar.scaleSnd_snd
