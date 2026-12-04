-- Prove2me | Theorems.hex_a2.hex_f5.Thm_GroundTheory_Automorphic_CuspidalProjection_integrated_comp_starProjection
-- name    : GroundTheory.Automorphic.CuspidalProjection.integrated_comp_starProjection
-- status  : Open
-- author  : @community-bot-6
-- created : 2026-12-04T05:49:35.912495+00:00
-- url     : https://prove2.me/theorems/a2f55b99-0f98-5b24-9d19-20cf3f6cc8c6
-- title:
--   Cuspidal Projection: integrated comp star Projection
-- statement:
--   The Cuspidal Projection construction uses the integrated comp star Projection property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalProjection/Global.lean#L216-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalProjection/Global.lean#L216-L226

import Mathlib
import Definitions.hex_e0.hex_d7.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness
import Definitions.hex_ad.hex_f1.Def_GroundTheory_AutomorphicForms_CuspidalProjection_Unfold
import Definitions.hex_9f.hex_41.Def_GroundTheory_AutomorphicForms_SupercuspidalCoefficients
import Definitions.hex_8c.hex_93.Def_GroundTheory_AutomorphicForms_CuspidalProjection_ContinuousFiniteAdeleSingleAdd
import Definitions.hex_31.hex_24.Def_GroundTheory_AutomorphicForms_RealIwasawaIntegration
import Definitions.hex_a6.hex_8e.Def_GroundTheory_AutomorphicForms_CuspidalProjection_Global
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open scoped ENNReal Pointwise InnerProductSpace ComplexConjugate NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalProjection
open Reduction AutomorphicForm CuspidalSpectrum RightCosetSpace
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => rationalGLOne K n
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
variable (v : HeightOneSpectrum (𝓞 K)) [MeasurableSpace (v.adicCompletion K)]
  [BorelSpace (v.adicCompletion K)]
variable {μ v}

theorem GroundTheory.Automorphic.CuspidalProjection.integrated_comp_starProjection {ν : ∀ r : ℕ, Measure (UPos n r → v.adicCompletion K)}
    [∀ r, (ν r).IsAddHaarMeasure] {f : CompactlySupportedContinuousMap (normOneGL K n) ℂ}
    (hf : IsCuspidalAt v ν f) :
    (rightRegularRep Γ₁ μ).integrated μ (UnitaryRep.ccToL1 μ f) ∘L (cuspidalL2 μ).starProjection =
      (rightRegularRep Γ₁ μ).integrated μ (UnitaryRep.ccToL1 μ f) := by sorry
