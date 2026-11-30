-- Prove2me | Theorems.hex_5a.hex_0b.Thm_GroundTheory_LocalField_transportedArtinMap_apply
-- name    : GroundTheory.LocalField.transportedArtinMap_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:20:48.671576+00:00
-- url     : https://prove2.me/theorems/5a0b88fb-b3a6-5c51-95b7-1f690e4bafb1
-- title:
--   Local Field: transported Artin Map apply
-- statement:
--   The Local Field construction uses the transported Artin Map apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalArtinTransport.lean#L264-L273
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalArtinTransport.lean#L264-L273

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

theorem GroundTheory.LocalField.transportedArtinMap_apply (x' : K'ˣ) {y : Ω} (hy : y ∈ maximalAbelianExtension K Ω) :
    ((transportedArtinMap K Ω e ε hε x'
      ⟨ε y, (mem_maximalAbelianExtension_transport_iff e ε hε).2 hy⟩ :
        maximalAbelianExtension K' Ω') : Ω') =
      ε ((localArtinMap K Ω (Units.map e.symm.toRingHom.toMonoidHom x') ⟨y, hy⟩ :
        maximalAbelianExtension K Ω) : Ω) := by sorry
