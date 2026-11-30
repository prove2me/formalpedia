-- Prove2me | Theorems.hex_b1.hex_12.Thm_GlobalTheory_CompanionTheory_WaveAll_lg_mul_unitary
-- name    : GlobalTheory.CompanionTheory.WaveAll.lg_mul_unitary
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:24:41.781055+00:00
-- url     : https://prove2.me/theorems/b1125b83-c91a-57fd-81ba-db751a199759
-- title:
--   Wave All: lg mul unitary
-- statement:
--   The Wave All construction uses the lg mul unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WaveSolutionExistence.lean#L171-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WaveSolutionExistence.lean#L171-L174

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

theorem GlobalTheory.CompanionTheory.WaveAll.lg_mul_unitary (hL : LgFacts) {x : Mat n} (hx : x ∈ GLs n) (k : Matrix.unitaryGroup (Fin n) ℂ) :
    lg (x * k.1) = lg x := by sorry
