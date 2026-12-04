-- Prove2me | Theorems.hex_99.hex_dd.Thm_GlobalTheory_T_matrix_coefficient_integrable_square
-- name    : GlobalTheory.T.matrix_coefficient_integrable_square
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T13:52:14.799535+00:00
-- url     : https://prove2.me/theorems/99dd4d74-17ba-5922-a296-d6fb97648b47
-- title:
--   T: matrix coefficient integrable square
-- statement:
--   The T construction uses the matrix coefficient integrable square property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MatrixCoefficientIntegrableSquareStatement.lean#L8-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MatrixCoefficientIntegrableSquareStatement.lean#L8-L13

import Mathlib
import Definitions.hex_ba.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatrixCoefficientIntegrableSquare
import Mathlib
import Definitions.hex_f0.hex_82.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsNormEmbId
import Definitions.hex_6d.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatrixCoefficientIntegrableSquareStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.CompanionTheory.UnitaryFramesMetricPeriods
open scoped InnerProductSpace
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.matrix_coefficient_integrable_square : ∀ {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [LocallyCompactSpace Γ]
    [SecondCountableTopology Γ] [MeasurableSpace Γ] [BorelSpace Γ] (ν : Measure Γ) [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B] (ρ : Γ → (B →L[ℂ] B)), IsU ρ → ∀ v : B, Integrable (fun g => ⟪v, ρ g v⟫_ℂ) ν → ∀ b : B,
    Integrable (fun g => ‖⟪b, ρ g v⟫_ℂ‖ ^ 2) ν ∧
    ∫ g, ‖⟪b, ρ g v⟫_ℂ‖ ^ 2 ∂ν ≤ (∫ g, ‖⟪v, ρ g v⟫_ℂ‖ ∂ν) * ‖b‖ ^ 2 := by sorry
