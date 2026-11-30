-- Prove2me | Theorems.hex_51.hex_1e.Thm_GroundTheory_PAdicHodge_Laurent_lowIndex_single_zero_one
-- name    : GroundTheory.PAdicHodge.Laurent.lowIndex_single_zero_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:56:27.657025+00:00
-- url     : https://prove2.me/theorems/511eaf70-177e-4a96-93d9-52b25d35aefb
-- title:
--   Laurent: low Index single zero one
-- statement:
--   The Laurent construction uses the low Index single zero one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/HighIndexSingleZeroOne.lean#L285-L287
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/HighIndexSingleZeroOne.lean#L285-L287

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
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
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable {K}
open GroundTheory.PAdicHodge.Laurent

theorem GroundTheory.PAdicHodge.Laurent.lowIndex_single_zero_one {ρ : ℝ} (hρ : 0 < ρ) :
    lowIndex (Pi.single 0 (1 : K)) ρ = 0 := by sorry
