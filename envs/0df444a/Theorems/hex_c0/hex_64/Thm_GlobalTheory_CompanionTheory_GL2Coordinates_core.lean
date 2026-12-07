-- Prove2me | Theorems.hex_c0.hex_64.Thm_GlobalTheory_CompanionTheory_GL2Coordinates_core
-- name    : GlobalTheory.CompanionTheory.GL2Coordinates.core
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:35:01.940211+00:00
-- url     : https://prove2.me/theorems/c064c646-37a7-5682-8032-74bdca376008
-- title:
--   GL2 Coordinates: core
-- statement:
--   The GL2 Coordinates construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GodementJacquetMinusTwo.lean#L170-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GodementJacquetMinusTwo.lean#L170-L193

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_e8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GodementJacquetMinusTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel ENNReal NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2Coordinates
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
variable (ν : Measure F) [ν.IsAddHaarMeasure]

theorem GlobalTheory.CompanionTheory.GL2Coordinates.core (K : F × F × F × F → ℝ≥0∞) (hK : Measurable K)
    (h0 : ∀ A B C D, A * D - B * C = 0 → K (A, B, C, D) = 0) :
    ∫⁻ A, ∫⁻ B, ∫⁻ C, ∫⁻ D, K (A, B, C, D) ∂ν ∂ν ∂ν ∂ν =
      ∫⁻ u, ∫⁻ v, ∫⁻ t, ∫⁻ y, Qc K u v t y ∂ν ∂ν ∂ν ∂ν := by sorry
