-- Prove2me | Theorems.hex_4a.hex_64.Thm_GroundTheory_Automorphic_GJMatrix_schwartzBruhatTensorPi_add
-- name    : GroundTheory.Automorphic.GJMatrix.schwartzBruhatTensorPi_add
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:47:22.32775+00:00
-- url     : https://prove2.me/theorems/4a640691-15ed-4bcf-ae67-039255a45e4e
-- title:
--   GJMatrix: schwartz Bruhat Tensor Pi add
-- statement:
--   The GJMatrix construction uses the schwartz Bruhat Tensor Pi add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJMatrixAdelic.lean#L302-L305
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJMatrixAdelic.lean#L302-L305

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

theorem GroundTheory.Automorphic.GJMatrix.schwartzBruhatTensorPi_add (φ : 𝓢(ι → mixedSpace K, ℂ)) (g h : (ι → 𝔸ᶠ[K]) → ℂ) :
    schwartzBruhatTensorPi φ (g + h) = schwartzBruhatTensorPi φ g + schwartzBruhatTensorPi φ h := by sorry
