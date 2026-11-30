-- Prove2me | Theorems.hex_9d.hex_91.Thm_GlobalTheory_CompanionTheory_WaveMult_Swap_gel_smooth
-- name    : GlobalTheory.CompanionTheory.WaveMult.Swap.gel_smooth
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:23:17.256915+00:00
-- url     : https://prove2.me/theorems/9d912ab8-8d88-5f3a-87dd-ef02b58156b5
-- title:
--   Swap: gel smooth
-- statement:
--   The Swap construction uses the gel smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ZOpSmooth.lean#L91-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ZOpSmooth.lean#L91-L97

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_4a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
import Definitions.hex_2c.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveSolutionExistence
import Definitions.hex_17.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZOpSmooth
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
open GlobalTheory.CompanionTheory.WaveAll
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveMult GlobalTheory.CompanionTheory.WaveMult.Swap
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem GlobalTheory.CompanionTheory.WaveMult.Swap.gel_smooth (hR : RCalc) {f : Mat n → V} (hf : ContDiffOn ℝ ∞ f (GLs n)) (s : Bool) (m : ℕ) :
    ContDiffOn ℝ ∞ (gel s m f) (GLs n) := by sorry
