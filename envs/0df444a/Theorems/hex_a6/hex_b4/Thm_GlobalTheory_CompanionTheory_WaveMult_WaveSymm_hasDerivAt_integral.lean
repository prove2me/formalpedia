-- Prove2me | Theorems.hex_a6.hex_b4.Thm_GlobalTheory_CompanionTheory_WaveMult_WaveSymm_hasDerivAt_integral
-- name    : GlobalTheory.CompanionTheory.WaveMult.WaveSymm.hasDerivAt_integral
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:30:26.746538+00:00
-- url     : https://prove2.me/theorems/a6b4adb3-9c5e-5264-8bb2-10ef2a256d1c
-- title:
--   Wave Symm: has Deriv At integral
-- statement:
--   The Wave Symm construction uses the has Deriv At integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WavePairingTimeSymmetry.lean#L67-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WavePairingTimeSymmetry.lean#L67-L114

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

theorem GlobalTheory.CompanionTheory.WaveMult.WaveSymm.hasDerivAt_integral (hL : LgFacts) (c c' : ℝ → Mat n → ℂ)
    (hc : ContinuousOn (Function.uncurry c) (Set.univ ×ˢ GLs n))
    (hc' : ContinuousOn (Function.uncurry c') (Set.univ ×ˢ GLs n))
    (hd : ∀ r, ∀ y ∈ GLs n, HasDerivAt (fun r => c r y) (c' r y) r)
    (hs : ∀ B : ℝ, ∃ R : ℝ, ∀ r, |r| ≤ B → ∀ y ∈ GLs n, R < lg y → c r y = 0 ∧ c' r y = 0) (r : ℝ) :
    HasDerivAt (fun r => ∫ y : G n, c r y.val ∂μ) (∫ y : G n, c' r y.val ∂μ) r := by sorry
