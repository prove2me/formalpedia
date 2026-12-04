-- Prove2me | Theorems.hex_bd.hex_64.Thm_GroundTheory_PAdicHodge_Robba_exists_norm1_eq
-- name    : GroundTheory.PAdicHodge.Robba.exists_norm1_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T17:55:53.450169+00:00
-- url     : https://prove2.me/theorems/bd64a00e-bbff-5a1e-9ece-cbcca07ce4c8
-- title:
--   Robba: exists norm1 eq
-- statement:
--   The Robba construction uses the exists norm1 eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaAmice.lean#L111-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaAmice.lean#L111-L122

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_30.hex_f3.Def_GroundTheory_PAdicHodge_RobbaLazard
import Definitions.hex_ce.hex_57.Def_GroundTheory_PAdicHodge_RobbaAmice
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
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.Robba

theorem GroundTheory.PAdicHodge.Robba.exists_norm1_eq [IsDiscreteValuationRing (normInteger K)] {f : Robba K}
    (hf : f ∈ bounded K) : ∃ n, norm1 f = ‖f.coeff n‖ := by sorry
