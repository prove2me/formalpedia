-- Prove2me | Theorems.hex_92.hex_98.Thm_P2M_GroundTheory_PAdicHodge_TeichLift__tail_mul_vInv_5a59d57feff1
-- name    : P2M_GroundTheory_PAdicHodge_TeichLift__tail_mul_vInv_5a59d57feff1
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:49:48.893154+00:00
-- url     : https://prove2.me/theorems/9298763d-0dd2-4d5f-a629-6caceb35e3ef
-- title:
--   P2 M Ground Theory PAdic Hodge Teich Lift  tail mul v Inv 5a59d57feff1: P2 M Ground Theory PAdic Hodge Teich Lift  tail mul v Inv 5a59d57feff1
-- statement:
--   The P2 M Ground Theory PAdic Hodge Teich Lift  tail mul v Inv 5a59d57feff1 construction uses the P2 M Ground Theory PAdic Hodge Teich Lift  tail mul v Inv 5a59d57feff1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/IsUnitOfRadOfMultEqZero.lean#L170-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/IsUnitOfRadOfMultEqZero.lean#L170-L172

import Mathlib
import Definitions.hex_3e.hex_58.Def_GroundTheory_PAdicHodge_ExistsIsRootForallNormPowMulLe
import Definitions.hex_0f.hex_ff.Def_GroundTheory_PAdicHodge_ExtRobbaPointDiv
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
import Definitions.hex_f6.hex_91.Def_GroundTheory_PAdicHodge_IsUnitOfRadOfMultEqZero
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
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable {ξ : T.int} (hξ : T.IsPrimOne ξ)
variable {ρ0 : Set.Ioo (0 : ℝ) 1}

theorem P2M_GroundTheory_PAdicHodge_TeichLift__tail_mul_vInv_5a59d57feff1 : (T.ξtail ξ : Γ) * (T.vInv hξ : Γ) = 1 := by sorry

alias «GroundTheory».«PAdicHodge».«TeichLift».«ξtail_mul_vInv» := P2M_GroundTheory_PAdicHodge_TeichLift__tail_mul_vInv_5a59d57feff1
