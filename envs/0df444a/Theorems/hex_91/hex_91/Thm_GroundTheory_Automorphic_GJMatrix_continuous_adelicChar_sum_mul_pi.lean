-- Prove2me | Theorems.hex_91.hex_91.Thm_GroundTheory_Automorphic_GJMatrix_continuous_adelicChar_sum_mul_pi
-- name    : GroundTheory.Automorphic.GJMatrix.continuous_adelicChar_sum_mul_pi
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:43:55.890395+00:00
-- url     : https://prove2.me/theorems/919122b9-d1e6-502d-8329-c5912d1d9a2f
-- title:
--   GJMatrix: continuous adelic Char sum mul pi
-- statement:
--   The GJMatrix construction uses the continuous adelic Char sum mul pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJMatrixAdelic.lean#L144-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJMatrixAdelic.lean#L144-L147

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

theorem GroundTheory.Automorphic.GJMatrix.continuous_adelicChar_sum_mul_pi (y : ι → 𝔸[K]) :
    Continuous fun x : ι → 𝔸[K] ↦ (adelicChar K (∑ i, x i * y i) : ℂ) := by sorry
