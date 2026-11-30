-- Prove2me | Theorems.hex_97.hex_26.Thm_GroundTheory_PAdicHodge_TeichLift_mult_nonneg
-- name    : GroundTheory.PAdicHodge.TeichLift.mult_nonneg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T03:59:24.709232+00:00
-- url     : https://prove2.me/theorems/9726e434-6af3-55f0-8719-45d3bd36e3f9
-- title:
--   Teich Lift: mult nonneg
-- statement:
--   The Teich Lift construction uses the mult nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaNewton.lean#L560-L561
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaNewton.lean#L560-L561

import Mathlib
import Definitions.hex_2e.hex_1b.Def_GroundTheory_PAdicHodge_ExtRobbaComplete
import Definitions.hex_ec.hex_c7.Def_GroundTheory_PAdicHodge_ExtRobbaNewton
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
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ) {ρ : ℝ}
variable {ρ0 : Set.Ioo (0 : ℝ) 1}

theorem GroundTheory.PAdicHodge.TeichLift.mult_nonneg (x : T.RobbaExt ρ0) (ρ : ℝ) : 0 ≤ T.mult x ρ := by sorry
