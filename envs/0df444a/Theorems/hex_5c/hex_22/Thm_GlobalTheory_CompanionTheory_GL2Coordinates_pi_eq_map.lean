-- Prove2me | Theorems.hex_5c.hex_22.Thm_GlobalTheory_CompanionTheory_GL2Coordinates_pi_eq_map
-- name    : GlobalTheory.CompanionTheory.GL2Coordinates.pi_eq_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:36:00.607729+00:00
-- url     : https://prove2.me/theorems/5c22ab77-8784-5367-bcdb-3b056b6e1f5c
-- title:
--   GL2 Coordinates: pi eq map
-- statement:
--   The GL2 Coordinates construction uses the pi eq map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GodementJacquetMinusTwo.lean#L205-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GodementJacquetMinusTwo.lean#L205-L213

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_e8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GodementJacquetMinusTwo
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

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

theorem GlobalTheory.CompanionTheory.GL2Coordinates.pi_eq_map (ν : Measure F) [ν.IsAddHaarMeasure] :
    (Measure.pi fun _ : Fin 2 × Fin 2 => ν) = (ν.prod (ν.prod (ν.prod ν))).map mat4 := by sorry
