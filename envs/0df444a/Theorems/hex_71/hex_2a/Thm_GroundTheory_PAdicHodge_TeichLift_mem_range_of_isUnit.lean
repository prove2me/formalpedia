-- Prove2me | Theorems.hex_71.hex_2a.Thm_GroundTheory_PAdicHodge_TeichLift_mem_range_of_isUnit
-- name    : GroundTheory.PAdicHodge.TeichLift.mem_range_of_isUnit
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:48:47.980395+00:00
-- url     : https://prove2.me/theorems/712a66de-38aa-5940-be4d-777e2f17f21f
-- title:
--   Teich Lift: mem range of is Unit
-- statement:
--   The Teich Lift construction uses the mem range of is Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaUnits.lean#L470-L543
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaUnits.lean#L470-L543

import Mathlib
import Definitions.hex_ee.hex_3d.Def_GroundTheory_PAdicHodge_ExtRobbaUnion
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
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
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable {ρ1 : Set.Ioo (0 : ℝ) 1}
variable [CompleteSpace L]

theorem GroundTheory.PAdicHodge.TeichLift.mem_range_of_isUnit {x : T.RobbaTilde} (hx : IsUnit x) : x ∈ T.edagToTilde.range := by sorry
