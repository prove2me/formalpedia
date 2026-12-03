-- Prove2me | Theorems.hex_ab.hex_c6.Thm_GroundTheory_PAdicHodge_Robba_isUnit_iff_isUnit_bounded
-- name    : GroundTheory.PAdicHodge.Robba.isUnit_iff_isUnit_bounded
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:11:00.8825+00:00
-- url     : https://prove2.me/theorems/abc64e61-0012-44bc-b347-1c53b664cd9d
-- title:
--   Robba: is Unit iff is Unit bounded
-- statement:
--   The Robba construction uses the is Unit iff is Unit bounded property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/HighIndexSingleZeroOne.lean#L392-L399
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/HighIndexSingleZeroOne.lean#L392-L399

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
open GroundTheory.PAdicHodge.Robba

theorem GroundTheory.PAdicHodge.Robba.isUnit_iff_isUnit_bounded {f : Robba K} :
    IsUnit f ↔ ∃ hf : f ∈ bounded K, IsUnit (⟨f, hf⟩ : bounded K) := by sorry
