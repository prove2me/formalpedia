-- Prove2me | Theorems.hex_6a.hex_30.Thm_GroundTheory_Automorphic_Adele2_finiteFourier_cosetIndicator_algebraMap
-- name    : GroundTheory.Automorphic.Adele2.finiteFourier_cosetIndicator_algebraMap
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T14:50:07.386056+00:00
-- url     : https://prove2.me/theorems/6a30d577-aeaf-5e5c-926c-a1e3e69676a6
-- title:
--   Adele2: finite Fourier coset Indicator algebra Map
-- statement:
--   The Adele2 construction uses the finite Fourier coset Indicator algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/AdelicFourier2TensorCosetIndicatorAlgebraMap.lean#L207-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/AdelicFourier2TensorCosetIndicatorAlgebraMap.lean#L207-L224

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

theorem GroundTheory.Automorphic.Adele2.finiteFourier_cosetIndicator_algebraMap {I : (FractionalIdeal (𝓞 K)⁰ K)ˣ} {b : 𝔸ᶠ[K]}
    {c : K} (hc : b - algebraMap K 𝔸ᶠ[K] c ∈ idealFiniteAdeles I) (η : K) :
    finiteFourier K (cosetIndicator I b) (algebraMap K 𝔸ᶠ[K] η) =
      ((finiteAdeleMeasure K (idealFiniteAdeles I)).toReal : ℂ) *
        if η ∈ (traceDualIdeal K I : FractionalIdeal (𝓞 K)⁰ K) then
          (𝐞 (mixedTraceForm K (mixedEmbedding K η) (mixedEmbedding K c)) : ℂ) else 0 := by sorry
