-- Prove2me | Theorems.hex_6f.hex_00.Thm_GlobalTheory_CompanionTheory_SuppBound_trace_mul_conjTranspose
-- name    : GlobalTheory.CompanionTheory.SuppBound.trace_mul_conjTranspose
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:22:03.359775+00:00
-- url     : https://prove2.me/theorems/6f0008af-a16c-55ea-b1e7-678c13a4a167
-- title:
--   Supp Bound: trace mul conj Transpose
-- statement:
--   The Supp Bound construction uses the trace mul conj Transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TraceMulConjTranspose.lean#L24-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TraceMulConjTranspose.lean#L24-L28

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

theorem GlobalTheory.CompanionTheory.SuppBound.trace_mul_conjTranspose (N : Matrix (Fin n) (Fin n) ℂ) : (N * Nᴴ).trace = (fr N : ℂ) := by sorry
