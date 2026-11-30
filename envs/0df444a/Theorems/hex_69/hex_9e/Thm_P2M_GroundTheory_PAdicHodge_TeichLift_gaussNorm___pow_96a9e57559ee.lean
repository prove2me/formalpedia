-- Prove2me | Theorems.hex_69.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_gaussNorm___pow_96a9e57559ee
-- name    : P2M_GroundTheory_PAdicHodge_TeichLift_gaussNorm___pow_96a9e57559ee
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:47:15.947038+00:00
-- url     : https://prove2.me/theorems/699e9c24-8d19-48bb-920a-fed1645d3bd8
-- title:
--   P2 M Ground Theory PAdic Hodge Teich Lift gauss Norm   pow 96a9e57559ee: P2 M Ground Theory PAdic Hodge Teich Lift gauss Norm   pow 96a9e57559ee
-- statement:
--   The P2 M Ground Theory PAdic Hodge Teich Lift gauss Norm   pow 96a9e57559ee construction uses the P2 M Ground Theory PAdic Hodge Teich Lift gauss Norm   pow 96a9e57559ee property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMApprox.lean#L80-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMApprox.lean#L80-L84

import Mathlib
import Definitions.hex_5c.hex_c4.Def_GroundTheory_PAdicHodge_ExtRobbaDMForward
import Definitions.hex_3b.hex_e0.Def_GroundTheory_PAdicHodge_ExtRobbaDMApprox
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}

theorem P2M_GroundTheory_PAdicHodge_TeichLift_gaussNorm___pow_96a9e57559ee (c : ℕ) {ρ : ℝ} (hρ0 : 0 < ρ) :
    ConvergesAt (T.coeffB (algebraMap Γ T.B T.π ^ c)) ρ ∧
      gaussNorm (T.coeffB (algebraMap Γ T.B T.π ^ c)) ρ = ρ ^ c := by sorry

alias «GroundTheory».«PAdicHodge».«TeichLift».«gaussNorm_π_pow» := P2M_GroundTheory_PAdicHodge_TeichLift_gaussNorm___pow_96a9e57559ee
