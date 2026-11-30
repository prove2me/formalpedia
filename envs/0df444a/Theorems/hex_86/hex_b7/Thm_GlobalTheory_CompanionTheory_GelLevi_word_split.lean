-- Prove2me | Theorems.hex_86.hex_b7.Thm_GlobalTheory_CompanionTheory_GelLevi_word_split
-- name    : GlobalTheory.CompanionTheory.GelLevi.word_split
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:59:51.974979+00:00
-- url     : https://prove2.me/theorems/86b738ee-87ef-5c2d-b85c-44fccda9ee38
-- title:
--   Gel Levi: word split
-- statement:
--   The Gel Levi construction uses the word split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GelfandOperatorNormal.lean#L69-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GelfandOperatorNormal.lean#L69-L87

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_ea.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryMemGLs
import Definitions.hex_56.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandOperatorNormal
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
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GelLevi
open GlobalTheory.CompanionTheory.RCalc (Pw)
variable {R ι M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.GelLevi.word_split (blk : ι → ℕ) (w : List (ι × ι)) :
    (∃ p x t, w = p ++ x :: t ∧ blk x.1 < blk x.2 ∧ ∀ q ∈ p, ¬ blk q.1 < blk q.2) ∨
      ∀ q ∈ w, ¬ blk q.1 < blk q.2 := by sorry
