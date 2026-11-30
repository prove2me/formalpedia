-- Prove2me | Theorems.hex_67.hex_29.Thm_GlobalTheory_CompanionTheory_WaveAll_cut_eq_zero
-- name    : GlobalTheory.CompanionTheory.WaveAll.cut_eq_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:29:29.743251+00:00
-- url     : https://prove2.me/theorems/67295af6-c009-5375-8ad1-de9134323ab7
-- title:
--   Wave All: cut eq zero
-- statement:
--   The Wave All construction uses the cut eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WaveSolutionExistence.lean#L168-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WaveSolutionExistence.lean#L168-L169

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_2c.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveSolutionExistence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ContDiff Topology
open PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveAll
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.WaveAll.cut_eq_zero {R : ℝ} {y : Mat n} (h : R + 1 < lg y) : cut R y = 0 := by sorry
