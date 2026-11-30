-- Prove2me | Theorems.hex_bc.hex_80.Thm_GroundTheory_PAdicHodge_Laurent_outDiv_fst_weight
-- name    : GroundTheory.PAdicHodge.Laurent.outDiv_fst_weight
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:24:16.347394+00:00
-- url     : https://prove2.me/theorems/bc80665e-c3d7-4a8e-b73e-f74e1156017f
-- title:
--   Laurent: out Div fst weight
-- statement:
--   The Laurent construction uses the out Div fst weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaDivision.lean#L219-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaDivision.lean#L219-L253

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
variable {P : ℤ → K} {L H : ℤ}
variable {τ : ℝ}

theorem GroundTheory.PAdicHodge.Laurent.outDiv_fst_weight (hτ : 0 < τ) (hPH : P H ≠ 0)
    (hout : ∀ i, ‖P i‖ * τ ^ i ≤ ‖P H‖ * τ ^ H) (k : ℕ) :
    ∀ j, ‖(outDiv P H k).1 j‖ * τ ^ j * (‖P H‖ * τ ^ H) ≤ τ ^ (H + k) := by sorry
