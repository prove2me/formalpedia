-- Prove2me | Theorems.hex_d9.hex_36.Thm_GlobalTheory_CompanionTheory_WaveMult_WaveAvg_good_Epow
-- name    : GlobalTheory.CompanionTheory.WaveMult.WaveAvg.good_Epow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:29:46.893132+00:00
-- url     : https://prove2.me/theorems/d936063f-9443-5ba9-9e5c-a732af839c1b
-- title:
--   Wave Avg: good Epow
-- statement:
--   The Wave Avg construction uses the good Epow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WaveTimeAverageIsWave.lean#L232-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WaveTimeAverageIsWave.lean#L232-L253

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_4a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
import Definitions.hex_d3.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOpenInvertibleMatrices
import Definitions.hex_b9.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothTimeRightDerivativesCommute
import Definitions.hex_fe.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveTimeReversal
import Definitions.hex_2c.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveSolutionExistence
import Definitions.hex_7e.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveUniqOfWaveSpeed
import Definitions.hex_6f.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveTimeAverageIsWave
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveMult GlobalTheory.CompanionTheory.WaveMult.WaveAvg
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [CompleteSpace V]

theorem GlobalTheory.CompanionTheory.WaveMult.WaveAvg.good_Epow (s : Bool) (m : ℕ) : ∀ a b : Fin n, Good (Epow (V := V) s m a b) := by sorry
