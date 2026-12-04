-- Prove2me | Theorems.hex_ae.hex_44.Thm_GroundTheory_Automorphic_GJMatrix_poisson_of_mem_schwartzBruhatPi
-- name    : GroundTheory.Automorphic.GJMatrix.poisson_of_mem_schwartzBruhatPi
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:23:38.488889+00:00
-- url     : https://prove2.me/theorems/ae44099a-463a-535c-ab9f-58d7a1e8774a
-- title:
--   GJMatrix: poisson of mem schwartz Bruhat Pi
-- statement:
--   The GJMatrix construction uses the poisson of mem schwartz Bruhat Pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJMatrixAdelic.lean#L340-L363
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJMatrixAdelic.lean#L340-L363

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

theorem GroundTheory.Automorphic.GJMatrix.poisson_of_mem_schwartzBruhatPi {F : (ι → 𝔸[K]) → ℂ} (hF : F ∈ schwartzBruhatPi K ι) :
    Summable (fun ξ : ι → K ↦ ‖F (fun i ↦ algebraMap K 𝔸[K] (ξ i))‖) ∧
      Summable (fun ξ : ι → K ↦ ‖adelicFourierPi K F (fun i ↦ algebraMap K 𝔸[K] (ξ i))‖) ∧
      ∑' ξ : ι → K, F (fun i ↦ algebraMap K 𝔸[K] (ξ i)) =
        ∑' ξ : ι → K, adelicFourierPi K F (fun i ↦ algebraMap K 𝔸[K] (ξ i)) := by sorry
