-- Prove2me | Theorems.hex_51.hex_80.Thm_GlobalTheory_CompanionTheory_GJPow_integrableOn_modulus_rpow
-- name    : GlobalTheory.CompanionTheory.GJPow.integrableOn_modulus_rpow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:53:43.315707+00:00
-- url     : https://prove2.me/theorems/51801d10-bf80-55fc-b2f8-89d238e9794e
-- title:
--   GJPow: integrable On modulus rpow
-- statement:
--   The GJPow construction uses the integrable On modulus rpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableOnModulusPowBall.lean#L98-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableOnModulusPowBall.lean#L98-L106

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

theorem GlobalTheory.CompanionTheory.GJPow.integrableOn_modulus_rpow :
    (ForS fun F _ _ _ _ _ _ ψ => ∀ α R : ℝ, 0 < α →
      IntegrableOn (fun y : F => (modulus y : ℝ) ^ (α - 1)) {y | (modulus y : ℝ) ≤ R}
        (selfDualMeasure ψ)) := by sorry
