-- Prove2me | Theorems.hex_89.hex_53.Thm_GlobalTheory_CompanionTheory_WaveAll_unitary_mem_GLs
-- name    : GlobalTheory.CompanionTheory.WaveAll.unitary_mem_GLs
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:24:40.584765+00:00
-- url     : https://prove2.me/theorems/8953cb54-2f91-55c5-a889-5deaca2db206
-- title:
--   Wave All: unitary mem GLs
-- statement:
--   The Wave All construction uses the unitary mem GLs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WaveSolutionExistence.lean#L25-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WaveSolutionExistence.lean#L25-L29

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

theorem GlobalTheory.CompanionTheory.WaveAll.unitary_mem_GLs (k : Matrix.unitaryGroup (Fin n) ℂ) : k.1 ∈ GLs n := by sorry
