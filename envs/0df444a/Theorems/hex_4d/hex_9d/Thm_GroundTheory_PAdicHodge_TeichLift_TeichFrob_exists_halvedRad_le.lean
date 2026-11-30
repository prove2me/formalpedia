-- Prove2me | Theorems.hex_4d.hex_9d.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_exists_halvedRad_le
-- name    : GroundTheory.PAdicHodge.TeichLift.TeichFrob.exists_halvedRad_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:50:27.264482+00:00
-- url     : https://prove2.me/theorems/4d9d8d77-ca7b-5984-988f-28f9fabe6f2d
-- title:
--   Teich Frob: exists halved Rad le
-- statement:
--   The Teich Frob construction uses the exists halved Rad le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExistsWeightLeOfConvergesAt.lean#L264-L271
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExistsWeightLeOfConvergesAt.lean#L264-L271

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

theorem GroundTheory.PAdicHodge.TeichLift.TeichFrob.exists_halvedRad_le (τ : Set.Ioo (0 : ℝ) 1) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ N : ℕ, ((halvedRad τ N : Set.Ioc (0 : ℝ) τ) : ℝ) ≤ ρ := by sorry
