-- Prove2me | Theorems.hex_83.hex_d1.Thm_P2M_GlobalTheory_CompanionTheory_LeviGen_cT_add__ead23c5e0e66
-- name    : P2M_GlobalTheory_CompanionTheory_LeviGen_cT_add__ead23c5e0e66
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:18:12.694933+00:00
-- url     : https://prove2.me/theorems/83d15f9c-1f9f-5328-af07-d6c6a815cb64
-- title:
--   P2 M Global Theory Companion Theory Levi Gen c T add  ead23c5e0e66: P2 M Global Theory Companion Theory Levi Gen c T add  ead23c5e0e66
-- statement:
--   The P2 M Global Theory Companion Theory Levi Gen c T add  ead23c5e0e66 construction uses the P2 M Global Theory Companion Theory Levi Gen c T add  ead23c5e0e66 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsUnitOfComm.lean#L37-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsUnitOfComm.lean#L37-L38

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeviGen
variable {A : Type} [CommRing A] {s : A →+* A} {n r : ℕ} {J : Matrix (Fin n) (Fin n) A}
  {X Y : Matrix (Fin n) (Fin r) A}
variable (s)

theorem P2M_GlobalTheory_CompanionTheory_LeviGen_cT_add__ead23c5e0e66 {m p : Type} (M N : Matrix m p A) : cT s (M + N) = cT s M + cT s N := by sorry

alias «GlobalTheory».«CompanionTheory».«LeviGen».«cT_add'» := P2M_GlobalTheory_CompanionTheory_LeviGen_cT_add__ead23c5e0e66
