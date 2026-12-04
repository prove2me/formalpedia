-- Prove2me | Theorems.hex_d9.hex_bb.Thm_GroundTheory_Automorphic_GJMatrix_tsum_algebraMap_eq_tsum_adelicFourierPi
-- name    : GroundTheory.Automorphic.GJMatrix.tsum_algebraMap_eq_tsum_adelicFourierPi
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T14:50:45.887818+00:00
-- url     : https://prove2.me/theorems/d9bb126c-e29c-5cbc-a4a6-dfb92dbb5e38
-- title:
--   GJMatrix: tsum algebra Map eq tsum adelic Fourier Pi
-- statement:
--   The GJMatrix construction uses the tsum algebra Map eq tsum adelic Fourier Pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJMatrixAdelic.lean#L365-L369
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJMatrixAdelic.lean#L365-L369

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

theorem GroundTheory.Automorphic.GJMatrix.tsum_algebraMap_eq_tsum_adelicFourierPi {F : (ι → 𝔸[K]) → ℂ}
    (hF : F ∈ schwartzBruhatPi K ι) :
    ∑' ξ : ι → K, F (fun i ↦ algebraMap K 𝔸[K] (ξ i)) =
      ∑' ξ : ι → K, adelicFourierPi K F (fun i ↦ algebraMap K 𝔸[K] (ξ i)) := by sorry
