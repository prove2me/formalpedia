-- Prove2me | Theorems.hex_7e.hex_ec.Thm_GlobalTheory_T_energy_density_pointwise_estimate
-- name    : GlobalTheory.T.energy_density_pointwise_estimate
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:22:43.03068+00:00
-- url     : https://prove2.me/theorems/7eec94e4-1f53-562e-b73f-65765d209450
-- title:
--   T: energy density pointwise estimate
-- statement:
--   The T construction uses the energy density pointwise estimate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EnergyDensityPointwiseEstimateStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EnergyDensityPointwiseEstimateStatement.lean#L10-L11

import Mathlib
import Definitions.hex_c8.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EnergyDensityPointwiseEstimate
import Definitions.hex_bd.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Rr
import Definitions.hex_8c.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EnergyDensityPointwiseEstimateStatement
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

theorem GlobalTheory.T.energy_density_pointwise_estimate : ∀ {W ι : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [Fintype ι] (w v : W) (Y : ι → W) (L : ι → ℝ) (A : W →L[ℝ] W) (C₁ C c φ : ℝ), 0 ≤ C₁ → C₁ * (1 + Fintype.card ι) ≤ C → c ≤ 0 → 0 ≤ φ → (∀ p, |L p| ≤ C₁) → c * C * (‖w‖ ^ 2 + (1 / 4) * ∑ p, ‖Y p‖ ^ 2 + ‖v‖ ^ 2) + φ * (2 * ⟪A v, w⟫_ℝ + 2 * ⟪w, v⟫_ℝ) - (1 / 2) * ∑ p, c * L p * ⟪Y p, w⟫_ℝ ≤ (‖A‖ + 1) * (φ * (‖w‖ ^ 2 + (1 / 4) * ∑ p, ‖Y p‖ ^ 2 + ‖v‖ ^ 2)) := by sorry
