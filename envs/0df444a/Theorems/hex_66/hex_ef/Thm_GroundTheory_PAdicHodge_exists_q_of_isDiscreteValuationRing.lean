-- Prove2me | Theorems.hex_66.hex_ef.Thm_GroundTheory_PAdicHodge_exists_q_of_isDiscreteValuationRing
-- name    : GroundTheory.PAdicHodge.exists_q_of_isDiscreteValuationRing
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:48:10.489524+00:00
-- url     : https://prove2.me/theorems/66ef5bcb-888f-4ffd-b255-85feef7e520f
-- title:
--   PAdic Hodge: exists q of is Discrete Valuation Ring
-- statement:
--   The PAdic Hodge construction uses the exists q of is Discrete Valuation Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaUnitApprox.lean#L455-L461
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaUnitApprox.lean#L455-L461

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_25.hex_5a.Def_GroundTheory_PAdicHodge_RobbaUnitApprox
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

theorem GroundTheory.PAdicHodge.exists_q_of_isDiscreteValuationRing [IsDiscreteValuationRing (normInteger K)] :
    ∃ q' : ℝ, 0 < q' ∧ q' < 1 ∧ ∀ x : K, 1 < ‖x‖ → 1 ≤ q' * ‖x‖ := by sorry
