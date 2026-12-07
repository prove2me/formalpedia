-- Prove2me | Theorems.hex_61.hex_a7.Thm_GlobalTheory_CompanionTheory_LeviGen_onPart_inv
-- name    : GlobalTheory.CompanionTheory.LeviGen.onPart_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:20:09.301178+00:00
-- url     : https://prove2.me/theorems/61a749fa-d490-5e6d-8f0a-66e881e10ec9
-- title:
--   Levi Gen: on Part inv
-- statement:
--   The Levi Gen construction uses the on Part inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsUnitOfComm.lean#L164-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsUnitOfComm.lean#L164-L166

import Mathlib
import Definitions.hex_9d.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDimensionalOfSlices
import Definitions.hex_89.hex_19.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsUnitOfComm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open Formalism.UG (cT)
noncomputable section
open Matrix
open Formalism.UG (cT)
noncomputable section
open Matrix
open Formalism.UG (cT)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeviGen
variable {A : Type} [CommRing A] {s : A →+* A} {n : ℕ} {J : Matrix (Fin n) (Fin n) A}
variable {Q Q' G H : Matrix (Fin n) (Fin n) A}

theorem GlobalTheory.CompanionTheory.LeviGen.onPart_inv (hQ : Q * Q = Q) (hc : G * Q = Q * G) (hGH : G * H = 1) (hHG : H * G = 1) :
    onPart Q G * onPart Q H = 1 := by sorry
