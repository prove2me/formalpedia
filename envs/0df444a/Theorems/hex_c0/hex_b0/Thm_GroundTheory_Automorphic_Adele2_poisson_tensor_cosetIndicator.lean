-- Prove2me | Theorems.hex_c0.hex_b0.Thm_GroundTheory_Automorphic_Adele2_poisson_tensor_cosetIndicator
-- name    : GroundTheory.Automorphic.Adele2.poisson_tensor_cosetIndicator
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:41:28.774111+00:00
-- url     : https://prove2.me/theorems/c0b01faa-1c90-51c8-9d4e-00886a263af5
-- title:
--   Adele2: poisson tensor coset Indicator
-- statement:
--   The Adele2 construction uses the poisson tensor coset Indicator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/AdelicFourier2TensorCosetIndicatorAlgebraMap.lean#L251-L272
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/AdelicFourier2TensorCosetIndicatorAlgebraMap.lean#L251-L272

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

theorem GroundTheory.Automorphic.Adele2.poisson_tensor_cosetIndicator (φ : 𝓢(Fin 2 → mixedSpace K, ℂ))
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (b : Fin 2 → 𝔸ᶠ[K]) :
    Summable (fun ξ : Fin 2 → K ↦ ‖schwartzBruhatTensor2 φ
        (finiteTensor2 fun i ↦ cosetIndicator I (b i)) (fun i ↦ algebraMap K 𝔸[K] (ξ i))‖) ∧
      Summable (fun ξ : Fin 2 → K ↦ ‖adelicFourier2 K (schwartzBruhatTensor2 φ
        (finiteTensor2 fun i ↦ cosetIndicator I (b i))) (fun i ↦ algebraMap K 𝔸[K] (ξ i))‖) ∧
      ∑' ξ : Fin 2 → K, schwartzBruhatTensor2 φ (finiteTensor2 fun i ↦ cosetIndicator I (b i))
          (fun i ↦ algebraMap K 𝔸[K] (ξ i)) =
        ∑' ξ : Fin 2 → K, adelicFourier2 K (schwartzBruhatTensor2 φ
          (finiteTensor2 fun i ↦ cosetIndicator I (b i))) (fun i ↦ algebraMap K 𝔸[K] (ξ i)) := by sorry
