-- Prove2me | Theorems.hex_c7.hex_aa.Thm_GroundTheory_Automorphic_GJMatrix_finiteTensor_cosetIndicator_algebraMap
-- name    : GroundTheory.Automorphic.GJMatrix.finiteTensor_cosetIndicator_algebraMap
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:44:01.076223+00:00
-- url     : https://prove2.me/theorems/c7aa4570-d269-5695-bc13-fdc185ef60a8
-- title:
--   GJMatrix: finite Tensor coset Indicator algebra Map
-- statement:
--   The GJMatrix construction uses the finite Tensor coset Indicator algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJMatrixAdelic.lean#L235-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJMatrixAdelic.lean#L235-L242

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

theorem GroundTheory.Automorphic.GJMatrix.finiteTensor_cosetIndicator_algebraMap {J : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    {b : ι → 𝔸ᶠ[K]} {c : ι → K}
    (hc : ∀ i, b i - algebraMap K 𝔸ᶠ[K] (c i) ∈ idealFiniteAdeles J) (ξ : ι → K) :
    finiteTensor (fun i ↦ cosetIndicator J (b i)) (fun i ↦ algebraMap K 𝔸ᶠ[K] (ξ i)) =
      (cosetPi K (fun _ ↦ J) c).indicator 1 ξ := by sorry
