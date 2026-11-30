-- Prove2me | Theorems.hex_d3.hex_03.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_ofRad__Ext_fbe22717fa4b
-- name    : P2M_GroundTheory_PAdicHodge_TeichLift_ofRad__Ext_fbe22717fa4b
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T18:47:30.083984+00:00
-- url     : https://prove2.me/theorems/d303b7b1-f965-5bd4-b684-4e1d884efbac
-- title:
--   P2 M Ground Theory PAdic Hodge Teich Lift of Rad  Ext fbe22717fa4b: P2 M Ground Theory PAdic Hodge Teich Lift of Rad  Ext fbe22717fa4b
-- statement:
--   The P2 M Ground Theory PAdic Hodge Teich Lift of Rad  Ext fbe22717fa4b construction uses the P2 M Ground Theory PAdic Hodge Teich Lift of Rad  Ext fbe22717fa4b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExistsWeightLeOfConvergesAt.lean#L483-L484
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExistsWeightLeOfConvergesAt.lean#L483-L484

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
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}

theorem P2M_GroundTheory_PAdicHodge_TeichLift_ofRad__Ext_fbe22717fa4b (ρ1 : Set.Ioo (0 : ℝ) 1) : T.ofRad ρ1 (T.πExt ρ1) = T.πTilde := by sorry

alias «GroundTheory».«PAdicHodge».«TeichLift».«ofRad_πExt» := P2M_GroundTheory_PAdicHodge_TeichLift_ofRad__Ext_fbe22717fa4b
