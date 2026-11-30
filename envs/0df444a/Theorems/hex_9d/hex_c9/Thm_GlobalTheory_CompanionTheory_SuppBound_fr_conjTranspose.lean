-- Prove2me | Theorems.hex_9d.hex_c9.Thm_GlobalTheory_CompanionTheory_SuppBound_fr_conjTranspose
-- name    : GlobalTheory.CompanionTheory.SuppBound.fr_conjTranspose
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:22:06.410392+00:00
-- url     : https://prove2.me/theorems/9dc9f6b1-6ff5-55c8-aacd-06a66a52e9eb
-- title:
--   Supp Bound: fr conj Transpose
-- statement:
--   The Supp Bound construction uses the fr conj Transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TraceMulConjTranspose.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TraceMulConjTranspose.lean#L19-L22

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_8e.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceMulConjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SuppBound
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.SuppBound.fr_conjTranspose (N : Matrix (Fin n) (Fin n) ℂ) : fr Nᴴ = fr N := by sorry
