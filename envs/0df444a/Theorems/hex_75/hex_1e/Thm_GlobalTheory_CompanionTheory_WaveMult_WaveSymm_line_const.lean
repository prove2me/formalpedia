-- Prove2me | Theorems.hex_75.hex_1e.Thm_GlobalTheory_CompanionTheory_WaveMult_WaveSymm_line_const
-- name    : GlobalTheory.CompanionTheory.WaveMult.WaveSymm.line_const
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:42:08.032121+00:00
-- url     : https://prove2.me/theorems/751e68ba-d3d3-5212-93fc-49c29527ffbd
-- title:
--   Wave Symm: line const
-- statement:
--   The Wave Symm construction uses the line const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WavePairingTimeSymmetry.lean#L384-L405
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WavePairingTimeSymmetry.lean#L384-L405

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
variable [MeasurableSpace (G n)] [BorelSpace (G n)] (μ : Measure (G n)) [μ.IsHaarMeasure]

theorem GlobalTheory.CompanionTheory.WaveMult.WaveSymm.line_const (hL : LgFacts) (hR : RCalc) {E : KMod n} {u v : ℝ → Mat n → E.V} (hu : IsWave E u) (hv : IsWave E v)
    (su : Sp u) (sv : Sp v) (β : ℝ) (hβ : β * β = 1) (t s r : ℝ) :
    Pr μ (dt u) v (t + 1 * r) (s + β * r) - (β : ℂ) * Pr μ u (dt v) (t + 1 * r) (s + β * r) =
      Pr μ (dt u) v t s - (β : ℂ) * Pr μ u (dt v) t s := by sorry
