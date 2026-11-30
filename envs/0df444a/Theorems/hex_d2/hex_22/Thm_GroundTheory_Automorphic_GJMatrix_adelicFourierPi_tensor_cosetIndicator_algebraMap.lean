-- Prove2me | Theorems.hex_d2.hex_22.Thm_GroundTheory_Automorphic_GJMatrix_adelicFourierPi_tensor_cosetIndicator_algebraMap
-- name    : GroundTheory.Automorphic.GJMatrix.adelicFourierPi_tensor_cosetIndicator_algebraMap
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:47:15.90466+00:00
-- url     : https://prove2.me/theorems/d2228ec9-53a0-415b-aed7-2bab206d4a0d
-- title:
--   GJMatrix: adelic Fourier Pi tensor coset Indicator algebra Map
-- statement:
--   The GJMatrix construction uses the adelic Fourier Pi tensor coset Indicator algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJMatrixAdelic.lean#L244-L268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJMatrixAdelic.lean#L244-L268

import Mathlib
import Definitions.hex_04.hex_a6.Def_GroundTheory_AutomorphicForms_GL2_AdelicFourier2TensorCosetIndicatorAlgebraMap
import Definitions.hex_d1.hex_1e.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixFinite
import Definitions.hex_3f.hex_1a.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixInfinite
import Definitions.hex_f8.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixAdelic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix
open GroundTheory.Global NumberField NumberField.mixedEmbedding IsDedekindDomain MeasureTheory Measure
  Filter
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap FourierTransform Real Classical
  nonZeroDivisors
set_option synthInstance.maxSize 1000
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

theorem GroundTheory.Automorphic.GJMatrix.adelicFourierPi_tensor_cosetIndicator_algebraMap (φ : 𝓢(ι → mixedSpace K, ℂ))
    {J : (FractionalIdeal (𝓞 K)⁰ K)ˣ} {b : ι → 𝔸ᶠ[K]} {c : ι → K}
    (hc : ∀ i, b i - algebraMap K 𝔸ᶠ[K] (c i) ∈ idealFiniteAdeles J) (η : ι → K) :
    adelicFourierPi K (schwartzBruhatTensorPi φ (finiteTensor fun i ↦ cosetIndicator J (b i)))
        (fun i ↦ algebraMap K 𝔸[K] (η i)) =
      ((finiteAdeleMeasure K (idealFiniteAdeles J)).toReal : ℂ) ^ Fintype.card ι *
        (cosetPi K (fun _ ↦ traceDualIdeal K J) 0).indicator
          (fun η ↦ mixedFourierPi K φ (embPi K η) *
            (𝐞 (mixedPairingPi K (embPi K η) (embPi K c)) : ℂ)) η := by sorry
