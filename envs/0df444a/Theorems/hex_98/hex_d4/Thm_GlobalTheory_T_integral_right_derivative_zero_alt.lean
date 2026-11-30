-- Prove2me | Theorems.hex_98.hex_d4.Thm_GlobalTheory_T_integral_right_derivative_zero_alt
-- name    : GlobalTheory.T.integral_right_derivative_zero_alt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:40:06.020455+00:00
-- url     : https://prove2.me/theorems/98d49c0c-4486-5f24-94ff-b13ec3112f14
-- title:
--   T: integral right derivative zero alt
-- statement:
--   The T construction uses the integral right derivative zero alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralRrEqZeroStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralRrEqZeroStatement.lean#L10-L11

import Mathlib
import Definitions.hex_f1.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralRrEqZero
import Definitions.hex_bd.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Rr
import Definitions.hex_80.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralRrEqZeroStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.integral_right_derivative_zero_alt : RCalc → ∀ {n : ℕ} [MeasurableSpace (G n)] [BorelSpace (G n)] (μ : Measure (G n)) [μ.IsHaarMeasure] (Ψ : Mat n → ℝ), ContDiffOn ℝ ∞ Ψ (GLs n) → (∃ R : ℝ, ∀ y ∈ GLs n, R < lg y → Ψ y = 0) → ∀ X : Mat n, ∫ y : G n, Rr X Ψ y.val ∂μ = 0 := by sorry
