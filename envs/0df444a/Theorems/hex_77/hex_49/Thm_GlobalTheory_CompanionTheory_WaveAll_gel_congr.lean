-- Prove2me | Theorems.hex_77.hex_49.Thm_GlobalTheory_CompanionTheory_WaveAll_gel_congr
-- name    : GlobalTheory.CompanionTheory.WaveAll.gel_congr
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:54:25.566938+00:00
-- url     : https://prove2.me/theorems/77497308-f5a5-5f66-951b-0acd99d3cc5c
-- title:
--   Wave All: gel congr
-- statement:
--   The Wave All construction uses the gel congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WaveSolutionExistence.lean#L57-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WaveSolutionExistence.lean#L57-L61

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
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem GlobalTheory.CompanionTheory.WaveAll.gel_congr {S : Set (Mat n)} (hS : IsOpen S) {f f' : Mat n → V} (h : Set.EqOn f f' S) (s : Bool) (m : ℕ) :
    Set.EqOn (gel s m f) (gel s m f') S := by sorry
