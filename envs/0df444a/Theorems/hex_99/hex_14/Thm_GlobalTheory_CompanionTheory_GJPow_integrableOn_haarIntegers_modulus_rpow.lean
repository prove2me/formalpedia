-- Prove2me | Theorems.hex_99.hex_14.Thm_GlobalTheory_CompanionTheory_GJPow_integrableOn_haarIntegers_modulus_rpow
-- name    : GlobalTheory.CompanionTheory.GJPow.integrableOn_haarIntegers_modulus_rpow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:55:10.226571+00:00
-- url     : https://prove2.me/theorems/99142523-8aad-566c-8cd9-62649454ea55
-- title:
--   GJPow: integrable On haar Integers modulus rpow
-- statement:
--   The GJPow construction uses the integrable On haar Integers modulus rpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableOnModulusPowBall.lean#L14-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableOnModulusPowBall.lean#L14-L96

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_88.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Row1
import Definitions.hex_80.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableOnModulusPowBall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GJPow
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.GJPow.integrableOn_haarIntegers_modulus_rpow {α : ℝ} (hα : 0 < α) (R : ℝ) :
    IntegrableOn (fun y : F => (GroundTheory.LocalField.modulus y : ℝ) ^ (α - 1))
      {y | (GroundTheory.LocalField.modulus y : ℝ) ≤ R} (haarIntegers F) := by sorry
