-- Prove2me | Theorems.hex_b0.hex_fe.Thm_GlobalTheory_CompanionTheory_SuppBound_norm_le_sqrt
-- name    : GlobalTheory.CompanionTheory.SuppBound.norm_le_sqrt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:24:52.734163+00:00
-- url     : https://prove2.me/theorems/b0fec121-4231-5a9e-9d9d-032c4e552167
-- title:
--   Supp Bound: norm le sqrt
-- statement:
--   The Supp Bound construction uses the norm le sqrt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TraceMulConjTranspose.lean#L105-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TraceMulConjTranspose.lean#L105-L107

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
attribute [local instance] Matrix.frobeniusNormedRing Matrix.frobeniusNormedAlgebra

theorem GlobalTheory.CompanionTheory.SuppBound.norm_le_sqrt {N : Matrix (Fin n) (Fin n) ℂ} {B : ℝ} (h : fr N ≤ B) : ‖N‖ ≤ √B := by sorry
