-- Prove2me | Theorems.hex_6d.hex_7d.Thm_GlobalTheory_CompanionTheory_SuppBound_bounded_of_conj
-- name    : GlobalTheory.CompanionTheory.SuppBound.bounded_of_conj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:24:39.024118+00:00
-- url     : https://prove2.me/theorems/6d7d7a9a-ab27-5293-98d0-ece64b30fbab
-- title:
--   Supp Bound: bounded of conj
-- statement:
--   The Supp Bound construction uses the bounded of conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TraceMulConjTranspose.lean#L183-L278
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TraceMulConjTranspose.lean#L183-L278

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

theorem GlobalTheory.CompanionTheory.SuppBound.bounded_of_conj (z : Fin n → ℂ) (hz : ∀ a, ‖z a‖ = 1) (hinj : Function.Injective fun a => z a ^ 2) (B : ℝ) :
    ∃ C : ℝ, ∀ y yi : Matrix (Fin n) (Fin n) ℂ, y * yi = 1 → yi * y = 1 →
      fr (yi * diagonal z * yiᴴ) ≤ B → fr (yᴴ * (diagonal z)ᴴ * y) ≤ B → fr y ≤ C ∧ fr yi ≤ C := by sorry
