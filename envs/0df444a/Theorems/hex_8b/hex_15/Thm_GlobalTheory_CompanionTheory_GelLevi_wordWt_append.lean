-- Prove2me | Theorems.hex_8b.hex_15.Thm_GlobalTheory_CompanionTheory_GelLevi_wordWt_append
-- name    : GlobalTheory.CompanionTheory.GelLevi.wordWt_append
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:29:31.296942+00:00
-- url     : https://prove2.me/theorems/8b15595d-11ca-5352-a545-06c923b2c309
-- title:
--   Gel Levi: word Wt append
-- statement:
--   The Gel Levi construction uses the word Wt append property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GelfandOperatorNormal.lean#L39-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GelfandOperatorNormal.lean#L39-L41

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

theorem GlobalTheory.CompanionTheory.GelLevi.wordWt_append (blk : ι → ℕ) (v w : List (ι × ι)) :
    wordWt blk (v ++ w) = wordWt blk v + wordWt blk w := by sorry
