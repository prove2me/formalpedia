-- Prove2me | Theorems.hex_4f.hex_bd.Thm_GlobalTheory_CompanionTheory_GL2Coordinates_Hf_zero
-- name    : GlobalTheory.CompanionTheory.GL2Coordinates.Hf_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:34:52.019514+00:00
-- url     : https://prove2.me/theorems/4fbd9c04-006a-5bfe-b821-b63ab2cbeab5
-- title:
--   GL2 Coordinates: Hf zero
-- statement:
--   The GL2 Coordinates construction uses the Hf zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GodementJacquetMinusTwo.lean#L237-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GodementJacquetMinusTwo.lean#L237-L240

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

theorem GlobalTheory.CompanionTheory.GL2Coordinates.Hf_zero (f : GL (Fin 2) F → ℝ≥0∞) {x : Fin 2 × Fin 2 → F}
    (hx : x ∉ Set.range (Measures.glChart F 2).toFun) : Hf f x = 0 := by sorry
