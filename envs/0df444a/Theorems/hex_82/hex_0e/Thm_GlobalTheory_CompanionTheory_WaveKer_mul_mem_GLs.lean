-- Prove2me | Theorems.hex_82.hex_0e.Thm_GlobalTheory_CompanionTheory_WaveKer_mul_mem_GLs
-- name    : GlobalTheory.CompanionTheory.WaveKer.mul_mem_GLs
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:55:51.71031+00:00
-- url     : https://prove2.me/theorems/820e55e6-a5e3-5a16-aba2-0c378baae56d
-- title:
--   Wave Ker: mul mem GLs
-- statement:
--   The Wave Ker construction uses the mul mem GLs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WaveKernelExistence.lean#L66-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WaveKernelExistence.lean#L66-L68

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_06.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveKernelExistence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped ContDiff ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveKer
open PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem GlobalTheory.CompanionTheory.WaveKer.mul_mem_GLs {n : ℕ} {x y : Mat n} (hx : x ∈ GLs n) (hy : y ∈ GLs n) : x * y ∈ GLs n := by sorry
