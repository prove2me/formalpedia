-- Prove2me | Theorems.hex_5f.hex_8b.Thm_GroundTheory_Automorphic_Adele2_adelicFourier2_mem_schwartzBruhat2
-- name    : GroundTheory.Automorphic.Adele2.adelicFourier2_mem_schwartzBruhat2
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:45:24.652654+00:00
-- url     : https://prove2.me/theorems/5f8b366c-0885-5413-ab1c-8fe56c3a78c3
-- title:
--   Adele2: adelic Fourier2 mem schwartz Bruhat2
-- statement:
--   The Adele2 construction uses the adelic Fourier2 mem schwartz Bruhat2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/AdelicFourier2TensorCosetIndicatorAlgebraMap.lean#L154-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/AdelicFourier2TensorCosetIndicatorAlgebraMap.lean#L154-L168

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

theorem GroundTheory.Automorphic.Adele2.adelicFourier2_mem_schwartzBruhat2 {F : (Fin 2 → 𝔸[K]) → ℂ}
    (hF : F ∈ schwartzBruhat2 K) : adelicFourier2 K F ∈ schwartzBruhat2 K := by sorry
