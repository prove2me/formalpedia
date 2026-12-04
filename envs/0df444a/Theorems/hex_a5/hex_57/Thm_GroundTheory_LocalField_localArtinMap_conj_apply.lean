-- Prove2me | Theorems.hex_a5.hex_57.Thm_GroundTheory_LocalField_localArtinMap_conj_apply
-- name    : GroundTheory.LocalField.localArtinMap_conj_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:42:19.67614+00:00
-- url     : https://prove2.me/theorems/a557fd73-632a-5ea7-a453-6c00db6ad10e
-- title:
--   Local Field: local Artin Map conj apply
-- statement:
--   The Local Field construction uses the local Artin Map conj apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalArtinFunctoriality.lean#L35-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalArtinFunctoriality.lean#L35-L44

import Mathlib
import Definitions.hex_d8.hex_f3.Def_GroundTheory_LocalFields_LocalArtinBaseChange
import Definitions.hex_3d.hex_07.Def_GroundTheory_LocalFields_LocalArtinTransport
import Definitions.hex_63.hex_ce.Def_GroundTheory_LocalFields_LocalArtinFunctoriality
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [IsSepClosure K Ω]
  (E : IntermediateField K Ω) [FiniteDimensional K E] (σ : Ω ≃ₐ[K] Ω)

theorem GroundTheory.LocalField.localArtinMap_conj_apply (x : Eˣ) {y : Ω} (hy : y ∈ maximalAbelianExtension E Ω) :
    σ ((localArtinMap E Ω x ⟨y, hy⟩ : maximalAbelianExtension E Ω) : Ω) =
      ((localArtinMap (E.map (σ : Ω →ₐ[K] Ω)) Ω
        (Units.map (IntermediateField.equivMap E (σ : Ω →ₐ[K] Ω)).toRingEquiv.toRingHom.toMonoidHom x)
          ⟨σ y, (mem_maximalAbelianExtension_transport_iff
            (IntermediateField.equivMap E (σ : Ω →ₐ[K] Ω)).toRingEquiv σ.toRingEquiv
            (fun _ => rfl)).2 hy⟩ : maximalAbelianExtension (E.map (σ : Ω →ₐ[K] Ω)) Ω) : Ω) := by sorry
