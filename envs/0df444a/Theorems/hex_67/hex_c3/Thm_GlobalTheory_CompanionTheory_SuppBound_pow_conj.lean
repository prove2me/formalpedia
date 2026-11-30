-- Prove2me | Theorems.hex_67.hex_c3.Thm_GlobalTheory_CompanionTheory_SuppBound_pow_conj
-- name    : GlobalTheory.CompanionTheory.SuppBound.pow_conj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:25:08.163207+00:00
-- url     : https://prove2.me/theorems/67c35472-e933-5a79-8dbd-11b833a15007
-- title:
--   Supp Bound: pow conj
-- statement:
--   The Supp Bound construction uses the pow conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TraceMulConjTranspose.lean#L119-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TraceMulConjTranspose.lean#L119-L126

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

theorem GlobalTheory.CompanionTheory.SuppBound.pow_conj {y yi : Matrix (Fin n) (Fin n) ℂ} (h1 : y * yi = 1) (h2 : yi * y = 1)
    (D : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) : (yi * D * y) ^ k = yi * D ^ k * y := by sorry
