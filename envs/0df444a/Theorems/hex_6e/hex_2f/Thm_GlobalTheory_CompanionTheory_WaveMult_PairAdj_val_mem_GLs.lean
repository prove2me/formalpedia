-- Prove2me | Theorems.hex_6e.hex_2f.Thm_GlobalTheory_CompanionTheory_WaveMult_PairAdj_val_mem_GLs
-- name    : GlobalTheory.CompanionTheory.WaveMult.PairAdj.val_mem_GLs
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:01:11.37009+00:00
-- url     : https://prove2.me/theorems/6e2f84f7-fd32-5175-bec5-f7f20dccd636
-- title:
--   Pair Adj: val mem GLs
-- statement:
--   The Pair Adj construction uses the val mem GLs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InnerIntegralLeft.lean#L110-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InnerIntegralLeft.lean#L110-L112

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_4a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
import Definitions.hex_0e.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InnerIntegralLeft
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.WaveMult
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveMult GlobalTheory.CompanionTheory.WaveMult.PairAdj
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.WaveMult.PairAdj.val_mem_GLs (y : G n) : y.val ∈ GLs n := by sorry
