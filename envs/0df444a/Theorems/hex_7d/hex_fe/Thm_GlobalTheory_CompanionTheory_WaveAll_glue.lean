-- Prove2me | Theorems.hex_7d.hex_fe.Thm_GlobalTheory_CompanionTheory_WaveAll_glue
-- name    : GlobalTheory.CompanionTheory.WaveAll.glue
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:29:23.787807+00:00
-- url     : https://prove2.me/theorems/7dfeb5bd-a57c-5069-9f44-c0102fe3b1db
-- title:
--   Wave All: glue
-- statement:
--   The Wave All construction uses the glue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WaveSolutionExistence.lean#L187-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WaveSolutionExistence.lean#L187-L236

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

theorem GlobalTheory.CompanionTheory.WaveAll.glue (hL : LgFacts) {E : KMod n} (c : ℝ) (U : ℕ → ℝ → Mat n → E.V) (hU : ∀ N, IsWave E (U N))
    (hst : ∀ (N M : ℕ) (t : ℝ), ∀ x ∈ GLs n, lg x + c * (1 + |t|) ≤ N → lg x + c * (1 + |t|) ≤ M → U N t x = U M t x) :
    ∃ u, IsWave E u ∧ ∀ (N : ℕ) (t : ℝ), ∀ x ∈ GLs n, lg x + c * (1 + |t|) ≤ N → u t x = U N t x := by sorry
