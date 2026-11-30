-- Prove2me | Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
-- name    : GroundTheory.PAdicHodge.Robba.single_zero_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:16:15.121081+00:00
-- url     : https://prove2.me/theorems/c428154b-90a1-41e0-9df9-7ee27cfc6bd5
-- title:
--   Robba: single zero one
-- statement:
--   The Robba construction uses the single zero one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/HighIndexSingleZeroOne.lean#L431-L431
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/HighIndexSingleZeroOne.lean#L431-L431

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

theorem GroundTheory.PAdicHodge.Robba.single_zero_one : single 0 (1 : K) = 1 := by sorry

attribute [defeq] GroundTheory.PAdicHodge.Robba.single_zero_one
