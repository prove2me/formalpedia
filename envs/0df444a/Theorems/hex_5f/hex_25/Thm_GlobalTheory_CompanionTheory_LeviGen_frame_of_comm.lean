-- Prove2me | Theorems.hex_5f.hex_25.Thm_GlobalTheory_CompanionTheory_LeviGen_frame_of_comm
-- name    : GlobalTheory.CompanionTheory.LeviGen.frame_of_comm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:19:04.817412+00:00
-- url     : https://prove2.me/theorems/5f250c52-b734-51ed-b1fd-8a9171f64f2d
-- title:
--   Levi Gen: frame of comm
-- statement:
--   The Levi Gen construction uses the frame of comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsUnitOfComm.lean#L210-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsUnitOfComm.lean#L210-L215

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

theorem GlobalTheory.CompanionTheory.LeviGen.frame_of_comm {m : ℕ} {Z W : Matrix (Fin n) (Fin m) A} (hWZ : cT s W * J * Z = 1) {G : Matrix (Fin n) (Fin n) A}
    (hc : G * (Z * cT s W * J) = Z * cT s W * J * G) : G * Z = Z * (cT s W * J * G * Z) := by sorry
