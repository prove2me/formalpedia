-- Prove2me | Theorems.hex_4a.hex_e3.Thm_P2M_GroundTheory_PAdicHodge_TeichLift__Ext_eq_normPtExt_4d77a0c2437d
-- name    : P2M_GroundTheory_PAdicHodge_TeichLift__Ext_eq_normPtExt_4d77a0c2437d
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T18:47:39.059157+00:00
-- url     : https://prove2.me/theorems/4ae34f06-82f8-5c5c-9297-227697ce325c
-- title:
--   P2 M Ground Theory PAdic Hodge Teich Lift  Ext eq norm Pt Ext 4d77a0c2437d: P2 M Ground Theory PAdic Hodge Teich Lift  Ext eq norm Pt Ext 4d77a0c2437d
-- statement:
--   The P2 M Ground Theory PAdic Hodge Teich Lift  Ext eq norm Pt Ext 4d77a0c2437d construction uses the P2 M Ground Theory PAdic Hodge Teich Lift  Ext eq norm Pt Ext 4d77a0c2437d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/IsUnitOfRadOfMultEqZero.lean#L254-L256
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/IsUnitOfRadOfMultEqZero.lean#L254-L256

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

theorem P2M_GroundTheory_PAdicHodge_TeichLift__Ext_eq_normPtExt_4d77a0c2437d (ρ0 : Set.Ioo (0 : ℝ) 1) :
    T.ξExt ξ ρ0 = T.normPtExt hξ ρ0 * T.normUnitInv (ξ := ξ) ρ0 := by sorry

alias «GroundTheory».«PAdicHodge».«TeichLift».«ξExt_eq_normPtExt» := P2M_GroundTheory_PAdicHodge_TeichLift__Ext_eq_normPtExt_4d77a0c2437d
