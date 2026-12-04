-- Prove2me | Theorems.hex_4a.hex_cf.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_TeichFrob_ordB_algebraMap___pow_mul_1f56650ef575
-- name    : P2M_GroundTheory_PAdicHodge_TeichLift_TeichFrob_ordB_algebraMap___pow_mul_1f56650ef575
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T08:15:17.763485+00:00
-- url     : https://prove2.me/theorems/4acf1a1d-43d7-55b5-8bf2-c76f55520000
-- title:
--   P2 M Ground Theory PAdic Hodge Teich Lift Teich Frob ord B algebra Map   pow mul 1f56650ef575: P2 M Ground Theory PAdic Hodge Teich Lift Teich Frob ord B algebra Map   pow mul 1f56650ef575
-- statement:
--   The P2 M Ground Theory PAdic Hodge Teich Lift Teich Frob ord B algebra Map   pow mul 1f56650ef575 construction uses the P2 M Ground Theory PAdic Hodge Teich Lift Teich Frob ord B algebra Map   pow mul 1f56650ef575 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaTrivialV.lean#L32-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaTrivialV.lean#L32-L41

import Mathlib
import Definitions.hex_0c.hex_0a.Def_GroundTheory_PAdicHodge_SlopeFiltration
import Definitions.hex_31.hex_0f.Def_GroundTheory_PAdicHodge_ExtRobbaEigen
import Definitions.hex_89.hex_7e.Def_GroundTheory_PAdicHodge_ExtRobbaOrd
import Definitions.hex_4a.hex_c4.Def_GroundTheory_PAdicHodge_DMTeichPow
import Definitions.hex_f9.hex_18.Def_GroundTheory_PAdicHodge_DMTeichBasic
import Definitions.hex_42.hex_b9.Def_GroundTheory_PAdicHodge_ExtRobbaTrivialV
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
open GroundTheory.PAdicHodge.TeichLift
open UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable (F : T.TeichFrob) [CompleteSpace L]

theorem P2M_GroundTheory_PAdicHodge_TeichLift_TeichFrob_ordB_algebraMap___pow_mul_1f56650ef575 (m : ℕ) {c : T.B} (hc : c ≠ 0) :
    T.ordB (algebraMap Γ T.B T.π ^ m * c) = m + T.ordB c := by sorry

alias «GroundTheory».«PAdicHodge».«TeichLift».«TeichFrob».«ordB_algebraMap_π_pow_mul» := P2M_GroundTheory_PAdicHodge_TeichLift_TeichFrob_ordB_algebraMap___pow_mul_1f56650ef575
