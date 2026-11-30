-- Prove2me | Theorems.hex_69.hex_0a.Thm_GroundTheory_Automorphic_Adele2_rightTranslate_schwartzBruhatTensor2
-- name    : GroundTheory.Automorphic.Adele2.rightTranslate_schwartzBruhatTensor2
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:41:29.272837+00:00
-- url     : https://prove2.me/theorems/690aacaf-b895-5dc0-81b0-6c684fbc48f5
-- title:
--   Adele2: right Translate schwartz Bruhat Tensor2
-- statement:
--   The Adele2 construction uses the right Translate schwartz Bruhat Tensor2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/AdelicFourier2TensorCosetIndicatorAlgebraMap.lean#L376-L394
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/AdelicFourier2TensorCosetIndicatorAlgebraMap.lean#L376-L394

import Mathlib
import Definitions.hex_01.hex_be.Def_GroundTheory_AutomorphicForms_GL2_SummableNormIffAndTsumEqCoset2
import Definitions.hex_36.hex_e7.Def_GroundTheory_AutomorphicForms_GL2_ExistsForallAddEqOfMemFiniteSchwartzBruhat2
import Definitions.hex_8d.hex_9e.Def_GroundTheory_AutomorphicForms_GL2_IdeleModuleDetOfMemMaxCompact
import Definitions.hex_47.hex_be.Def_GroundTheory_AutomorphicForms_ReductionMeasure
import Definitions.hex_99.hex_0f.Def_GroundTheory_GlobalFields_TateThesis_AdelePoisson
import Definitions.hex_04.hex_a6.Def_GroundTheory_AutomorphicForms_GL2_AdelicFourier2TensorCosetIndicatorAlgebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Adele2
open GroundTheory.Global NumberField NumberField.mixedEmbedding IsDedekindDomain MeasureTheory Measure Filter
  Matrix
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap FourierTransform Real Classical
  nonZeroDivisors
set_option synthInstance.maxSize 1000
noncomputable section
variable {K : Type*} [Field K] [NumberField K]

theorem GroundTheory.Automorphic.Adele2.rightTranslate_schwartzBruhatTensor2 (g : GL (Fin 2) 𝔸[K])
    (φ : 𝓢(Fin 2 → mixedSpace K, ℂ)) (h : (Fin 2 → 𝔸ᶠ[K]) → ℂ) :
    rightTranslate g (schwartzBruhatTensor2 φ h) =
      schwartzBruhatTensor2
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
          (vecMulCLE (Matrix.GeneralLinearGroup.map infRingHom g)) φ)
        (fun z ↦ h (z ᵥ* ((Matrix.GeneralLinearGroup.map finRingHom g : GL (Fin 2) 𝔸ᶠ[K]) :
          Matrix (Fin 2) (Fin 2) 𝔸ᶠ[K]))) := by sorry
