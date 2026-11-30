-- Prove2me | Theorems.hex_ae.hex_16.Thm_GroundTheory_Automorphic_Adele2_finiteTensor2_cosetIndicator_algebraMap
-- name    : GroundTheory.Automorphic.Adele2.finiteTensor2_cosetIndicator_algebraMap
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:41:03.146131+00:00
-- url     : https://prove2.me/theorems/ae16372a-81a0-5088-9362-ff64b775570c
-- title:
--   Adele2: finite Tensor2 coset Indicator algebra Map
-- statement:
--   The Adele2 construction uses the finite Tensor2 coset Indicator algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/AdelicFourier2TensorCosetIndicatorAlgebraMap.lean#L197-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/AdelicFourier2TensorCosetIndicatorAlgebraMap.lean#L197-L205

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

theorem GroundTheory.Automorphic.Adele2.finiteTensor2_cosetIndicator_algebraMap {I : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    {b : Fin 2 → 𝔸ᶠ[K]} {c : Fin 2 → K}
    (hc : ∀ i, b i - algebraMap K 𝔸ᶠ[K] (c i) ∈ idealFiniteAdeles I) (ξ : Fin 2 → K) :
    finiteTensor2 (fun i ↦ cosetIndicator I (b i)) (fun i ↦ algebraMap K 𝔸ᶠ[K] (ξ i)) =
      (coset2 K (fun _ ↦ I) c).indicator 1 ξ := by sorry
