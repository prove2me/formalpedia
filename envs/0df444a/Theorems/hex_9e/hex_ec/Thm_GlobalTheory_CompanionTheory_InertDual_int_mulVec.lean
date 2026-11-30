-- Prove2me | Theorems.hex_9e.hex_ec.Thm_GlobalTheory_CompanionTheory_InertDual_int_mulVec
-- name    : GlobalTheory.CompanionTheory.InertDual.int_mulVec
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-24T17:01:37.440926+00:00
-- url     : https://prove2.me/theorems/9eecd8fb-4acf-4dff-952d-16295182fd71
-- title:
--   Inert Dual: int mul Vec
-- statement:
--   The Inert Dual construction uses the int mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/TwistedProofs/DualPairingExists.lean#L51-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/TwistedProofs/DualPairingExists.lean#L51-L54

import Mathlib
import Definitions.hex_b9.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasLenOfLatLen
import Definitions.hex_08.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_DualPairingExists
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.InertDual
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {N : ℕ}

theorem GlobalTheory.CompanionTheory.InertDual.int_mulVec {M : Matrix (Fin N) (Fin N) L} (hM : IsInt M) {w : Fin N → L} (hw : ∀ i, w i ∈ intL L) (i : Fin N) :
    (M *ᵥ w) i ∈ intL L := by sorry
