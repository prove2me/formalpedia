-- Prove2me | Theorems.hex_7d.hex_fa.Thm_GlobalTheory_CompanionTheory_WaveSpd_UnitaryCurve_hasDerivAt_exp_smul_zero
-- name    : GlobalTheory.CompanionTheory.WaveSpd.UnitaryCurve.hasDerivAt_exp_smul_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:33:19.762636+00:00
-- url     : https://prove2.me/theorems/7dfaf578-c95a-55d6-a9e8-1f9754856d3e
-- title:
--   Unitary Curve: has Deriv At exp smul zero
-- statement:
--   The Unitary Curve construction uses the has Deriv At exp smul zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SkewHermitianUnitaryFlow.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SkewHermitianUnitaryFlow.lean#L20-L24

import Mathlib
import Definitions.hex_bd.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Rr
import Definitions.hex_ae.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SkewHermitianUnitaryFlow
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveSpd GlobalTheory.CompanionTheory.WaveSpd.UnitaryCurve
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

theorem GlobalTheory.CompanionTheory.WaveSpd.UnitaryCurve.hasDerivAt_exp_smul_zero {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℂ) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp (t • Y)) Y 0 := by sorry
