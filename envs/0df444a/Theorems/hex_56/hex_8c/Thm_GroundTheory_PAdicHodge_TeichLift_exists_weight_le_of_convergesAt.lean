-- Prove2me | Theorems.hex_56.hex_8c.Thm_GroundTheory_PAdicHodge_TeichLift_exists_weight_le_of_convergesAt
-- name    : GroundTheory.PAdicHodge.TeichLift.exists_weight_le_of_convergesAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:48:26.377349+00:00
-- url     : https://prove2.me/theorems/568cd8d2-0afd-56f4-8fc0-fcef82bf9d56
-- title:
--   Teich Lift: exists weight le of converges At
-- statement:
--   The Teich Lift construction uses the exists weight le of converges At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExistsWeightLeOfConvergesAt.lean#L103-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExistsWeightLeOfConvergesAt.lean#L103-L109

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

theorem GroundTheory.PAdicHodge.TeichLift.exists_weight_le_of_convergesAt {a : ℤ → L} {ρ : ℝ} (h : ConvergesAt a ρ) {ε : ℝ}
    (hε : 0 < ε) : ∃ K : ℤ, ∀ k, K ≤ k → ‖a k‖ * ρ ^ k ≤ ε := by sorry
