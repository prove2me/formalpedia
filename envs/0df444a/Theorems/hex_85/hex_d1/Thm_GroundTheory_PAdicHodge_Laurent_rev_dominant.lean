-- Prove2me | Theorems.hex_85.hex_d1.Thm_GroundTheory_PAdicHodge_Laurent_rev_dominant
-- name    : GroundTheory.PAdicHodge.Laurent.rev_dominant
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:22:07.372894+00:00
-- url     : https://prove2.me/theorems/85d115d7-5150-5b3b-8a80-3cb81bdc0d0c
-- title:
--   Laurent: rev dominant
-- statement:
--   The Laurent construction uses the rev dominant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaDivision.lean#L411-L413
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaDivision.lean#L411-L413

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_84.hex_ea.Def_GroundTheory_PAdicHodge_RobbaDivision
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
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.Laurent
variable {P : ℤ → K} {L H : ℤ} {τ : ℝ}

theorem GroundTheory.PAdicHodge.Laurent.rev_dominant (hτ : 0 < τ) {N : ℤ} (hdom : ∀ i, ‖P i‖ * τ ^ i ≤ ‖P N‖ * τ ^ N) :
    ∀ i, ‖rev P i‖ * τ⁻¹ ^ i ≤ ‖rev P (-N)‖ * τ⁻¹ ^ (-N) := by sorry
