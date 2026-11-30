-- Prove2me | Theorems.hex_d0.hex_6b.Thm_GlobalTheory_CompanionTheory_InertLevi_gram_apply
-- name    : GlobalTheory.CompanionTheory.InertLevi.gram_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-24T17:03:31.147976+00:00
-- url     : https://prove2.me/theorems/d06ba71a-4d70-4ecd-89cd-c708bfae275c
-- title:
--   Inert Levi: gram apply
-- statement:
--   The Inert Levi construction uses the gram apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/TwistedProofs/LeviDecompositionExists.lean#L28-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/TwistedProofs/LeviDecompositionExists.lean#L28-L45

import Mathlib
import Definitions.hex_b9.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasLenOfLatLen
import Definitions.hex_dd.hex_66.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_LeviDecompositionExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.UG Matrix GlobalTheory.SatakeWeyl GlobalTheory.InertZeta
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.InertLevi
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {σ : L →+* L} {N : ℕ}

theorem GlobalTheory.CompanionTheory.InertLevi.gram_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) L) (i j : Fin n) :
    (cT σ M * antiJ L n * M) i j = ∑ k, σ (M k i) * M k.rev j := by sorry
