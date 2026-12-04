-- Prove2me | Theorems.hex_a7.hex_6b.Thm_GroundTheory_LocalField_localArtinMap_algEquiv_apply
-- name    : GroundTheory.LocalField.localArtinMap_algEquiv_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:34:41.256148+00:00
-- url     : https://prove2.me/theorems/a76ba337-e785-5ec5-aa50-09712f5c8ab4
-- title:
--   Local Field: local Artin Map alg Equiv apply
-- statement:
--   The Local Field construction uses the local Artin Map alg Equiv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalArtinTransport.lean#L391-L402
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalArtinTransport.lean#L391-L402

import Mathlib
import Definitions.hex_d9.hex_c5.Def_GroundTheory_LocalFields_LocalArtinUniqueness
import Definitions.hex_3d.hex_07.Def_GroundTheory_LocalFields_LocalArtinTransport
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
variable {K K' : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field K'] [ValuativeRel K'] [TopologicalSpace K'] [IsNonarchimedeanLocalField K']
variable {Ω Ω' : Type*} [Field Ω] [Field Ω'] [Algebra K Ω] [Algebra K' Ω'] [IsSepClosure K Ω]
  [IsSepClosure K' Ω']
variable [Algebra K Ω'] [IsSepClosure K Ω']

theorem GroundTheory.LocalField.localArtinMap_algEquiv_apply (ε : Ω ≃ₐ[K] Ω') (x : Kˣ) {y : Ω}
    (hy : y ∈ maximalAbelianExtension K Ω) :
    ε ((localArtinMap K Ω x ⟨y, hy⟩ : maximalAbelianExtension K Ω) : Ω) =
      ((localArtinMap K Ω' x ⟨ε y, (mem_maximalAbelianExtension_transport_iff (RingEquiv.refl K)
        ε.toRingEquiv (fun c => ε.commutes c)).2 hy⟩ : maximalAbelianExtension K Ω') : Ω') := by sorry
