-- Prove2me | Theorems.hex_bd.hex_ad.Thm_GroundTheory_PAdicHodge_Laurent_norm_sub_mul_le_max
-- name    : GroundTheory.PAdicHodge.Laurent.norm_sub_mul_le_max
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:31:23.923468+00:00
-- url     : https://prove2.me/theorems/bdad80ec-1e89-45a0-8cdc-5ff68c0b997d
-- title:
--   Laurent: norm sub mul le max
-- statement:
--   The Laurent construction uses the norm sub mul le max property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaDivision.lean#L120-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaDivision.lean#L120-L123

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

theorem GroundTheory.PAdicHodge.Laurent.norm_sub_mul_le_max (x y : K) {w : ℝ} (hw : 0 ≤ w) :
    ‖x - y‖ * w ≤ max (‖x‖ * w) (‖y‖ * w) := by sorry
