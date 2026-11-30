-- Prove2me | Theorems.hex_95.hex_5c.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeffB__B_zpow_mul_a6603f258d7c
-- name    : P2M_GroundTheory_PAdicHodge_TeichLift_coeffB__B_zpow_mul_a6603f258d7c
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:37:16.174988+00:00
-- url     : https://prove2.me/theorems/955c43a5-9817-52da-bf27-50e9e5c32378
-- title:
--   P2 M Ground Theory PAdic Hodge Teich Lift coeff B  B zpow mul a6603f258d7c: P2 M Ground Theory PAdic Hodge Teich Lift coeff B  B zpow mul a6603f258d7c
-- statement:
--   The P2 M Ground Theory PAdic Hodge Teich Lift coeff B  B zpow mul a6603f258d7c construction uses the P2 M Ground Theory PAdic Hodge Teich Lift coeff B  B zpow mul a6603f258d7c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaFixedTerm.lean#L90-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaFixedTerm.lean#L90-L103

import Mathlib
import Definitions.hex_f9.hex_18.Def_GroundTheory_PAdicHodge_DMTeichBasic
import Definitions.hex_4a.hex_c4.Def_GroundTheory_PAdicHodge_DMTeichPow
import Definitions.hex_41.hex_0a.Def_GroundTheory_PAdicHodge_ExtRobbaFixedTerm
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

theorem P2M_GroundTheory_PAdicHodge_TeichLift_coeffB__B_zpow_mul_a6603f258d7c (i : ℤ) (x : Γ) :
    T.coeffB (T.πB ^ i * algebraMap Γ T.B x) = fun k => T.zcoeff x (k - i) := by sorry

alias «GroundTheory».«PAdicHodge».«TeichLift».«coeffB_πB_zpow_mul» := P2M_GroundTheory_PAdicHodge_TeichLift_coeffB__B_zpow_mul_a6603f258d7c
