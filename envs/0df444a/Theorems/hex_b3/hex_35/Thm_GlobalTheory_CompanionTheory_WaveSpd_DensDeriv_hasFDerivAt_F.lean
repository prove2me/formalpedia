-- Prove2me | Theorems.hex_b3.hex_35.Thm_GlobalTheory_CompanionTheory_WaveSpd_DensDeriv_hasFDerivAt_F
-- name    : GlobalTheory.CompanionTheory.WaveSpd.DensDeriv.hasFDerivAt_F
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:24:54.063047+00:00
-- url     : https://prove2.me/theorems/b335662c-9fea-5b69-b647-843aeb630e3e
-- title:
--   Dens Deriv: has FDeriv At F
-- statement:
--   The Dens Deriv construction uses the has FDeriv At F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EnergyDensityTimeDerivative.lean#L28-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EnergyDensityTimeDerivative.lean#L28-L31

import Definitions.hex_bd.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Rr
import Definitions.hex_c7.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EnergyDensityTimeDerivative
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.WaveSpd
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveSpd GlobalTheory.CompanionTheory.WaveSpd.DensDeriv
variable {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {U : Set E} {u : ℝ → E → W}

theorem GlobalTheory.CompanionTheory.WaveSpd.DensDeriv.hasFDerivAt_F (hU : IsOpen U)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Set.univ ×ˢ U)) (s : ℝ) {y : E} (hy : y ∈ U) :
    HasFDerivAt (Function.uncurry u) (fderiv ℝ (Function.uncurry u) (s, y)) (s, y) := by sorry
