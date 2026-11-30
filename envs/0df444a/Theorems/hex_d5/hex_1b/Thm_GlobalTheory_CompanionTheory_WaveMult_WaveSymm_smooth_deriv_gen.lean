-- Prove2me | Theorems.hex_d5.hex_1b.Thm_GlobalTheory_CompanionTheory_WaveMult_WaveSymm_smooth_deriv_gen
-- name    : GlobalTheory.CompanionTheory.WaveMult.WaveSymm.smooth_deriv_gen
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:23:41.384979+00:00
-- url     : https://prove2.me/theorems/d51b1603-7ff1-5da0-9986-15786623bb03
-- title:
--   Wave Symm: smooth deriv gen
-- statement:
--   The Wave Symm construction uses the smooth deriv gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WavePairingTimeSymmetry.lean#L118-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WavePairingTimeSymmetry.lean#L118-L140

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

theorem GlobalTheory.CompanionTheory.WaveMult.WaveSymm.smooth_deriv_gen {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : ℝ → X → V) {S : Set X} (hS : IsOpen S) (h : ContDiffOn ℝ ∞ (Function.uncurry a) (Set.univ ×ˢ S)) :
    ContDiffOn ℝ ∞ (Function.uncurry fun t y => deriv (fun s => a s y) t) (Set.univ ×ˢ S) ∧
      ∀ t, ∀ y ∈ S, HasDerivAt (fun s => a s y) (deriv (fun s => a s y) t) t := by sorry
