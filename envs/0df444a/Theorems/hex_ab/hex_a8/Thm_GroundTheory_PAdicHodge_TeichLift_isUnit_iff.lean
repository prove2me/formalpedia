-- Prove2me | Theorems.hex_ab.hex_a8.Thm_GroundTheory_PAdicHodge_TeichLift_isUnit_iff
-- name    : GroundTheory.PAdicHodge.TeichLift.isUnit_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:49:13.263134+00:00
-- url     : https://prove2.me/theorems/aba85333-24cf-5d56-afe3-e8f5dd61e315
-- title:
--   Teich Lift: is Unit iff
-- statement:
--   The Teich Lift construction uses the is Unit iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaUnits.lean#L545-L552
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaUnits.lean#L545-L552

import Mathlib
import Definitions.hex_ee.hex_3d.Def_GroundTheory_PAdicHodge_ExtRobbaUnion
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
import Theorems.hex_1c.hex_0c.Thm_GroundTheory_PAdicHodge_Robba_isUnit_iff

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

theorem GroundTheory.PAdicHodge.TeichLift.isUnit_iff (x : T.RobbaTilde) : IsUnit x ↔ x ≠ 0 ∧ x ∈ T.edagToTilde.range := by sorry
