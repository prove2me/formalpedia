-- Prove2me | Theorems.hex_bc.hex_98.Thm_GlobalTheory_CompanionTheory_WaveMult_WaveSymm_sm_at
-- name    : GlobalTheory.CompanionTheory.WaveMult.WaveSymm.sm_at
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:23:40.240444+00:00
-- url     : https://prove2.me/theorems/bc98067b-e936-5afe-837d-5dd7c16449fd
-- title:
--   Wave Symm: sm at
-- statement:
--   The Wave Symm construction uses the sm at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WavePairingTimeSymmetry.lean#L163-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WavePairingTimeSymmetry.lean#L163-L167

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_4a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
import Definitions.hex_ab.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandOperatorAdjointStatement
import Definitions.hex_f5.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveCptBoundedTime
import Definitions.hex_50.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WavePairingTimeSymmetry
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveMult GlobalTheory.CompanionTheory.WaveMult.WaveSymm
variable {n : ℕ}
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem GlobalTheory.CompanionTheory.WaveMult.WaveSymm.sm_at {a : ℝ → Mat n → V} (h : Sm a) (t : ℝ) : ContDiffOn ℝ ∞ (a t) (GLs n) := by sorry
