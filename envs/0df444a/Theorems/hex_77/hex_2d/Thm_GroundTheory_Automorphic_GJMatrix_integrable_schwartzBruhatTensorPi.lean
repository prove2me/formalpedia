-- Prove2me | Theorems.hex_77.hex_2d.Thm_GroundTheory_Automorphic_GJMatrix_integrable_schwartzBruhatTensorPi
-- name    : GroundTheory.Automorphic.GJMatrix.integrable_schwartzBruhatTensorPi
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:46:03.038825+00:00
-- url     : https://prove2.me/theorems/772d9568-ccc2-49a9-98a3-26bdaeaa47f8
-- title:
--   GJMatrix: integrable schwartz Bruhat Tensor Pi
-- statement:
--   The GJMatrix construction uses the integrable schwartz Bruhat Tensor Pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJMatrixAdelic.lean#L101-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJMatrixAdelic.lean#L101-L107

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

theorem GroundTheory.Automorphic.GJMatrix.integrable_schwartzBruhatTensorPi (φ : 𝓢(ι → mixedSpace K, ℂ))
    {g : (ι → 𝔸ᶠ[K]) → ℂ} (hg : g ∈ finiteSchwartzBruhatPi K) :
    Integrable (schwartzBruhatTensorPi φ g) (adeleMeasurePi K) := by sorry
