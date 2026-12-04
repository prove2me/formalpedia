-- Prove2me | Theorems.hex_d5.hex_88.Thm_GlobalTheory_T_summable_schwartz_of_summable_seminorms
-- name    : GlobalTheory.T.summable_schwartz_of_summable_seminorms
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T15:02:41.926498+00:00
-- url     : https://prove2.me/theorems/d588e318-6960-5d14-b105-e3fd1e3df79d
-- title:
--   T: summable schwartz of summable seminorms
-- statement:
--   The T construction uses the summable schwartz of summable seminorms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SummableSchwartzOfSummableSeminormsStatement.lean#L7-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SummableSchwartzOfSummableSeminormsStatement.lean#L7-L9

import Mathlib
import Definitions.hex_f9.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummableSchwartzOfSummableSeminorms
import Mathlib
import Definitions.hex_76.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowForm
import Definitions.hex_d1.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummableSchwartzOfSummableSeminormsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.summable_schwartz_of_summable_seminorms : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (t : ℕ → SchwartzMap E ℂ),
    (∀ k n, Summable (fun j => SchwartzMap.seminorm ℂ k n (t j))) → Summable t := by sorry
