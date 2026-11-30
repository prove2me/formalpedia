-- Prove2me | Theorems.hex_be.hex_1c.Thm_GroundTheory_Automorphic_GJMatrix_schwartzBruhatTensorPi_algebraMap
-- name    : GroundTheory.Automorphic.GJMatrix.schwartzBruhatTensorPi_algebraMap
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T14:56:04.878901+00:00
-- url     : https://prove2.me/theorems/be1c566a-70a3-49dc-a446-cf819acd78b5
-- title:
--   GJMatrix: schwartz Bruhat Tensor Pi algebra Map
-- statement:
--   The GJMatrix construction uses the schwartz Bruhat Tensor Pi algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJMatrixAdelic.lean#L229-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJMatrixAdelic.lean#L229-L233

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

theorem GroundTheory.Automorphic.GJMatrix.schwartzBruhatTensorPi_algebraMap (φ : 𝓢(ι → mixedSpace K, ℂ))
    (g : (ι → 𝔸ᶠ[K]) → ℂ) (ξ : ι → K) :
    schwartzBruhatTensorPi φ g (fun i ↦ algebraMap K 𝔸[K] (ξ i)) =
      φ (embPi K ξ) * g (fun i ↦ algebraMap K 𝔸ᶠ[K] (ξ i)) := by sorry
