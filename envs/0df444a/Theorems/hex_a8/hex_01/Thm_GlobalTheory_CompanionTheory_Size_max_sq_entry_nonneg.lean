-- Prove2me | Theorems.hex_a8.hex_01.Thm_GlobalTheory_CompanionTheory_Size_max_sq_entry_nonneg
-- name    : GlobalTheory.CompanionTheory.Size.max_sq_entry_nonneg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:30:57.254086+00:00
-- url     : https://prove2.me/theorems/a801de2f-e472-5b40-8c6f-3938422d03ae
-- title:
--   Size: max sq entry nonneg
-- statement:
--   The Size construction uses the max sq entry nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SizeBasicOfConjPlaces.lean#L31-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SizeBasicOfConjPlaces.lean#L31-L32

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_50.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SizeBasicOfConjPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Size

theorem GlobalTheory.CompanionTheory.Size.max_sq_entry_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ s2 A := by sorry
