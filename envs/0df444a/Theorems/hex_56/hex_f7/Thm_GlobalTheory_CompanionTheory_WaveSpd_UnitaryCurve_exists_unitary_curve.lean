-- Prove2me | Theorems.hex_56.hex_f7.Thm_GlobalTheory_CompanionTheory_WaveSpd_UnitaryCurve_exists_unitary_curve
-- name    : GlobalTheory.CompanionTheory.WaveSpd.UnitaryCurve.exists_unitary_curve
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:33:17.475158+00:00
-- url     : https://prove2.me/theorems/56f769e7-29e8-5160-be71-8cc6fa55f993
-- title:
--   Unitary Curve: exists unitary curve
-- statement:
--   The Unitary Curve construction uses the exists unitary curve property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SkewHermitianUnitaryFlow.lean#L38-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SkewHermitianUnitaryFlow.lean#L38-L52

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
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem GlobalTheory.CompanionTheory.WaveSpd.UnitaryCurve.exists_unitary_curve : ∀ {n : ℕ} (Y : Mat n), Yᴴ = -Y →
    ∃ c : ℝ → Matrix.unitaryGroup (Fin n) ℂ, Continuous c ∧ c 0 = 1 ∧
      (∀ s t, c (s + t) = c s * c t) ∧ HasDerivAt (fun t => (c t).1) Y 0 := by sorry
