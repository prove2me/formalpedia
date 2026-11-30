-- Prove2me | Theorems.hex_74.hex_3d.Thm_P2M_GroundTheory_PAdicHodge_TeichLift__Ext_pow_eq_ofAll_b381a5ec6797
-- name    : P2M_GroundTheory_PAdicHodge_TeichLift__Ext_pow_eq_ofAll_b381a5ec6797
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T18:47:27.883445+00:00
-- url     : https://prove2.me/theorems/743d7523-4a73-5d2b-8902-694828a2bc5c
-- title:
--   P2 M Ground Theory PAdic Hodge Teich Lift  Ext pow eq of All b381a5ec6797: P2 M Ground Theory PAdic Hodge Teich Lift  Ext pow eq of All b381a5ec6797
-- statement:
--   The P2 M Ground Theory PAdic Hodge Teich Lift  Ext pow eq of All b381a5ec6797 construction uses the P2 M Ground Theory PAdic Hodge Teich Lift  Ext pow eq of All b381a5ec6797 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExistsWeightLeOfConvergesAt.lean#L78-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExistsWeightLeOfConvergesAt.lean#L78-L86

import Mathlib
import Definitions.hex_3b.hex_e0.Def_GroundTheory_PAdicHodge_ExtRobbaDMApprox
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
import Definitions.hex_ec.hex_c7.Def_GroundTheory_PAdicHodge_ExtRobbaNewton
import Definitions.hex_01.hex_df.Def_GroundTheory_PAdicHodge_ExistsWeightLeOfConvergesAt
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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable {T}

theorem P2M_GroundTheory_PAdicHodge_TeichLift__Ext_pow_eq_ofAll_b381a5ec6797 (c : ℕ) (σ : Set.Ioo (0 : ℝ) 1) :
    T.πExt σ ^ c = T.ofAll _ (convAll_π_pow c) σ := by sorry

alias «GroundTheory».«PAdicHodge».«TeichLift».«πExt_pow_eq_ofAll» := P2M_GroundTheory_PAdicHodge_TeichLift__Ext_pow_eq_ofAll_b381a5ec6797
