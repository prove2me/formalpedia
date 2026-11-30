-- Prove2me | Theorems.hex_b4.hex_dd.Thm_GlobalTheory_CompanionTheory_InertSpan_blockMatrix_first
-- name    : GlobalTheory.CompanionTheory.InertSpan.blockMatrix_first
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-24T16:51:15.115805+00:00
-- url     : https://prove2.me/theorems/b4dd9f9f-ebc1-453b-9ef8-bf1cf405204e
-- title:
--   Inert Span: block Matrix first
-- statement:
--   The Inert Span construction uses the block Matrix first property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/TwistedProofs/SpanEquality.lean#L50-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/TwistedProofs/SpanEquality.lean#L50-L51

import Mathlib
import Definitions.hex_b9.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasLenOfLatLen
import Definitions.hex_fc.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_SpanEquality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.UG Matrix GlobalTheory.InertZeta
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.InertSpan
variable {L : Type} [Field L] {N : ℕ}

theorem GlobalTheory.CompanionTheory.InertSpan.blockMatrix_first (p : Fin (N + 2) → L) (M : Fin N → Fin (N + 2) → L) (l : Fin (N + 2) → L) :
    mat3 p M l 0 = p := by sorry

attribute [defeq] GlobalTheory.CompanionTheory.InertSpan.blockMatrix_first
