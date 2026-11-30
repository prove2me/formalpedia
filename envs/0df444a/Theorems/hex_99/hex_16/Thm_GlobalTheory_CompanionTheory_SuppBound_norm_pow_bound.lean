-- Prove2me | Theorems.hex_99.hex_16.Thm_GlobalTheory_CompanionTheory_SuppBound_norm_pow_bound
-- name    : GlobalTheory.CompanionTheory.SuppBound.norm_pow_bound
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:24:50.349789+00:00
-- url     : https://prove2.me/theorems/99166828-a5e3-5f72-9787-0821adb45f11
-- title:
--   Supp Bound: norm pow bound
-- statement:
--   The Supp Bound construction uses the norm pow bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TraceMulConjTranspose.lean#L145-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TraceMulConjTranspose.lean#L145-L155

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

theorem GlobalTheory.CompanionTheory.SuppBound.norm_pow_bound {g : Matrix (Fin n) (Fin n) ℂ} {b : ℝ} (hb : ‖g‖ ≤ b) (k : ℕ) :
    ‖g ^ k‖ ≤ ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ * b ^ k := by sorry
