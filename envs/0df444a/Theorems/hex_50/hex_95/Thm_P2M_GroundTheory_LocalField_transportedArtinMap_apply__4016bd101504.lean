-- Prove2me | Theorems.hex_50.hex_95.Thm_P2M_GroundTheory_LocalField_transportedArtinMap_apply__4016bd101504
-- name    : P2M_GroundTheory_LocalField_transportedArtinMap_apply__4016bd101504
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:21:42.190061+00:00
-- url     : https://prove2.me/theorems/5095bedb-f077-5d5a-bd20-cd74fc7e2ac4
-- title:
--   P2 M Ground Theory Local Field transported Artin Map apply  4016bd101504: P2 M Ground Theory Local Field transported Artin Map apply  4016bd101504
-- statement:
--   The P2 M Ground Theory Local Field transported Artin Map apply  4016bd101504 construction uses the P2 M Ground Theory Local Field transported Artin Map apply  4016bd101504 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalArtinTransport.lean#L276-L286
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalArtinTransport.lean#L276-L286

import Mathlib
import Definitions.hex_d9.hex_c5.Def_GroundTheory_LocalFields_LocalArtinUniqueness
import Definitions.hex_3d.hex_07.Def_GroundTheory_LocalFields_LocalArtinTransport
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
variable {K K' : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field K'] [ValuativeRel K'] [TopologicalSpace K'] [IsNonarchimedeanLocalField K']
  {Ω Ω' : Type*} [Field Ω] [Field Ω'] [Algebra K Ω] [Algebra K' Ω'] [IsSepClosure K Ω]
  [IsSepClosure K' Ω']
  (e : K ≃+* K') (he : ∀ x y : K, e x ≤ᵥ e y ↔ x ≤ᵥ y)
  (ε : Ω ≃+* Ω') (hε : ∀ x : K, ε (algebraMap K Ω x) = algebraMap K' Ω' (e x))
omit [ValuativeRel K'] [TopologicalSpace K'] [IsNonarchimedeanLocalField K']

theorem P2M_GroundTheory_LocalField_transportedArtinMap_apply__4016bd101504 (x' : K'ˣ) {y' : Ω'}
    (hy' : y' ∈ maximalAbelianExtension K' Ω') :
    ((transportedArtinMap K Ω e ε hε x' ⟨y', hy'⟩ : maximalAbelianExtension K' Ω') : Ω') =
      ε ((localArtinMap K Ω (Units.map e.symm.toRingHom.toMonoidHom x')
        ⟨ε.symm y', (mem_maximalAbelianExtension_transport_iff e ε hε).1
          (by rwa [RingEquiv.apply_symm_apply])⟩ : maximalAbelianExtension K Ω) : Ω) := by sorry

alias «GroundTheory».«LocalField».«transportedArtinMap_apply'» := P2M_GroundTheory_LocalField_transportedArtinMap_apply__4016bd101504
