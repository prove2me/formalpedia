-- Prove2me | Theorems.hex_79.hex_79.Thm_GlobalTheory_CompanionTheory_WaveSpd_SmCalc_smooth_field
-- name    : GlobalTheory.CompanionTheory.WaveSpd.SmCalc.smooth_field
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:23:49.300453+00:00
-- url     : https://prove2.me/theorems/797959eb-878a-5673-a12f-e17038043798
-- title:
--   Sm Calc: smooth field
-- statement:
--   The Sm Calc construction uses the smooth field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SmoothTimeRightDerivativesCommute.lean#L65-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SmoothTimeRightDerivativesCommute.lean#L65-L76

import Definitions.hex_bd.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Rr
import Definitions.hex_b9.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothTimeRightDerivativesCommute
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveSpd
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.WaveSpd
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory.CompanionTheory.WaveSpd.SmCalc
variable {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {u : ℝ → E → W} {O : Set E}

theorem GlobalTheory.CompanionTheory.WaveSpd.SmCalc.smooth_field (hO : IsOpen O)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Set.univ ×ˢ O))
    {V : E → E} (hV : ContDiff ℝ ∞ V) :
    ContDiffOn ℝ ∞ (Function.uncurry fun s y => fderiv ℝ (u s) y (V y)) (Set.univ ×ˢ O) := by sorry
