-- Prove2me | Theorems.hex_b8.hex_15.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_continuous_extFrob
-- name    : GroundTheory.PAdicHodge.TeichLift.TeichFrob.continuous_extFrob
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:47:00.158497+00:00
-- url     : https://prove2.me/theorems/b815fb0f-afde-53ae-be57-b0146c84d106
-- title:
--   Teich Frob: continuous ext Frob
-- statement:
--   The Teich Frob construction uses the continuous ext Frob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExistsWeightLeOfConvergesAt.lean#L250-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExistsWeightLeOfConvergesAt.lean#L250-L251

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
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable (F : T.TeichFrob)

theorem GroundTheory.PAdicHodge.TeichLift.TeichFrob.continuous_extFrob (σ : Set.Ioo (0 : ℝ) 1) : Continuous (F.extFrob σ) := by sorry
