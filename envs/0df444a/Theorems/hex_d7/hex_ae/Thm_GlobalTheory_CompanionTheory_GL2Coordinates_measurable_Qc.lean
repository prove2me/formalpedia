-- Prove2me | Theorems.hex_d7.hex_ae.Thm_GlobalTheory_CompanionTheory_GL2Coordinates_measurable_Qc
-- name    : GlobalTheory.CompanionTheory.GL2Coordinates.measurable_Qc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:35:04.786564+00:00
-- url     : https://prove2.me/theorems/d7aecdad-770b-5867-94d2-9cb760251e17
-- title:
--   GL2 Coordinates: measurable Qc
-- statement:
--   The GL2 Coordinates construction uses the measurable Qc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GodementJacquetMinusTwo.lean#L130-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GodementJacquetMinusTwo.lean#L130-L137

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

theorem GlobalTheory.CompanionTheory.GL2Coordinates.measurable_Qc {K : F × F × F × F → ℝ≥0∞} (hK : Measurable K) :
    Measurable fun p : F × F × F × F => Qc K p.1 p.2.1 p.2.2.1 p.2.2.2 := by sorry
