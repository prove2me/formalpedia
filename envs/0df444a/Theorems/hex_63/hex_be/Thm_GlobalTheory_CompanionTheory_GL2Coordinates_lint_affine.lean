-- Prove2me | Theorems.hex_63.hex_be.Thm_GlobalTheory_CompanionTheory_GL2Coordinates_lint_affine
-- name    : GlobalTheory.CompanionTheory.GL2Coordinates.lint_affine
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:35:15.32121+00:00
-- url     : https://prove2.me/theorems/63bec66d-5003-51ed-838e-b577cf512c61
-- title:
--   GL2 Coordinates: lint affine
-- statement:
--   The GL2 Coordinates construction uses the lint affine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GodementJacquetMinusTwo.lean#L28-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GodementJacquetMinusTwo.lean#L28-L32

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

theorem GlobalTheory.CompanionTheory.GL2Coordinates.lint_affine {a : F} (ha : a ≠ 0) (b : F) (g : F → ℝ≥0∞) :
    ∫⁻ x, g x ∂ν = (modulus a : ℝ≥0∞) * ∫⁻ x, g (a * x + b) ∂ν := by sorry
