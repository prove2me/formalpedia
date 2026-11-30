-- Prove2me | Theorems.hex_cb.hex_3f.Thm_GroundTheory_PAdicHodge_TeichLift_mem_Edag
-- name    : GroundTheory.PAdicHodge.TeichLift.mem_Edag
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T13:02:12.516508+00:00
-- url     : https://prove2.me/theorems/cb3fafff-37bc-48f1-a966-0ddd1c9e5718
-- title:
--   Teich Lift: mem Edag
-- statement:
--   The Teich Lift construction uses the mem Edag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaBounded.lean#L737-L737
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaBounded.lean#L737-L737

import Mathlib
import Definitions.hex_c2.hex_46.Def_GroundTheory_PAdicHodge_ExtRobbaTeich
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_4a.hex_d7.Def_GroundTheory_PAdicHodge_ExtRobbaBounded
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
open Laurent Filter Topology
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ) {ρ : ℝ}
variable {b c : T.B}

theorem GroundTheory.PAdicHodge.TeichLift.mem_Edag : b ∈ T.Edag ↔ ∃ ρ : Set.Ioo (0 : ℝ) 1, b ∈ T.Econ ρ := by sorry
