-- Prove2me | Theorems.hex_c4.hex_c6.Thm_GroundTheory_Automorphic_Adele2_adelicFourier2_tensor_cosetIndicator_algebraMap
-- name    : GroundTheory.Automorphic.Adele2.adelicFourier2_tensor_cosetIndicator_algebraMap
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:42:59.384785+00:00
-- url     : https://prove2.me/theorems/c4c6ed78-7f2f-5a00-a139-2004869f6114
-- title:
--   Adele2: adelic Fourier2 tensor coset Indicator algebra Map
-- statement:
--   The Adele2 construction uses the adelic Fourier2 tensor coset Indicator algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/AdelicFourier2TensorCosetIndicatorAlgebraMap.lean#L226-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/AdelicFourier2TensorCosetIndicatorAlgebraMap.lean#L226-L240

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

theorem GroundTheory.Automorphic.Adele2.adelicFourier2_tensor_cosetIndicator_algebraMap (φ : 𝓢(Fin 2 → mixedSpace K, ℂ))
    {I : (FractionalIdeal (𝓞 K)⁰ K)ˣ} {b : Fin 2 → 𝔸ᶠ[K]} {c : Fin 2 → K}
    (hc : ∀ i, b i - algebraMap K 𝔸ᶠ[K] (c i) ∈ idealFiniteAdeles I) (η : Fin 2 → K) :
    adelicFourier2 K (schwartzBruhatTensor2 φ (finiteTensor2 fun i ↦ cosetIndicator I (b i)))
        (fun i ↦ algebraMap K 𝔸[K] (η i)) =
      ((finiteAdeleMeasure K (idealFiniteAdeles I)).toReal : ℂ) ^ 2 *
        (coset2 K (fun _ ↦ traceDualIdeal K I) 0).indicator
          (fun η ↦ mixedFourier2 K φ (emb2 K η) *
            (𝐞 (mixedPairing2 K (emb2 K η) (emb2 K c)) : ℂ)) η := by sorry
