-- Prove2me | Theorems.hex_92.hex_25.Thm_GlobalTheory_CompanionTheory_GL2Coordinates_fibre
-- name    : GlobalTheory.CompanionTheory.GL2Coordinates.fibre
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:35:18.134531+00:00
-- url     : https://prove2.me/theorems/922522a6-9f8d-5a5c-b3ca-e6185a31b597
-- title:
--   GL2 Coordinates: fibre
-- statement:
--   The GL2 Coordinates construction uses the fibre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GodementJacquetMinusTwo.lean#L34-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GodementJacquetMinusTwo.lean#L34-L71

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

theorem GlobalTheory.CompanionTheory.GL2Coordinates.fibre {A B : F} (hB : B ≠ 0) (G : F → F → ℝ≥0∞) (hG : Measurable (Function.uncurry G))
    (h0 : ∀ C D, A * D - B * C = 0 → G C D = 0) :
    ∫⁻ C, ∫⁻ D, G C D ∂ν ∂ν = ∫⁻ y, ∫⁻ t, (if y = 0 then 0 else
      (((modulus y)⁻¹ : ℝ≥0) : ℝ≥0∞) * G (-(t * A / y) - y / B) (-(t * B / y))) ∂ν ∂ν := by sorry
