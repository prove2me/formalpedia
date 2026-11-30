-- Prove2me | Theorems.hex_5c.hex_5f.Thm_GlobalTheory_CompanionTheory_SuppBound_norm_sq_eq
-- name    : GlobalTheory.CompanionTheory.SuppBound.norm_sq_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:22:08.370458+00:00
-- url     : https://prove2.me/theorems/5c5f7186-06b7-534b-bb8e-a5e7da92dac3
-- title:
--   Supp Bound: norm sq eq
-- statement:
--   The Supp Bound construction uses the norm sq eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TraceMulConjTranspose.lean#L101-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TraceMulConjTranspose.lean#L101-L103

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

theorem GlobalTheory.CompanionTheory.SuppBound.norm_sq_eq (N : Matrix (Fin n) (Fin n) ℂ) : ‖N‖ ^ 2 = fr N := by sorry
