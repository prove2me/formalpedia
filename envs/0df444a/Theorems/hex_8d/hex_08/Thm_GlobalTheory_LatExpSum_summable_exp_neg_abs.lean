-- Prove2me | Theorems.hex_8d.hex_08.Thm_GlobalTheory_LatExpSum_summable_exp_neg_abs
-- name    : GlobalTheory.LatExpSum.summable_exp_neg_abs
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-24T17:57:32.820772+00:00
-- url     : https://prove2.me/theorems/8d08d8e0-726f-4244-a7ad-33be5dfde575
-- title:
--   Lat Exp Sum: summable exp neg abs
-- statement:
--   The Lat Exp Sum construction uses the summable exp neg abs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SummableExpNegTraceTotallyPositiveFractionalIdea.lean#L43-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SummableExpNegTraceTotallyPositiveFractionalIdea.lean#L43-L50

import Mathlib
import Definitions.hex_0e.hex_a6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_OmegaFactorization
import Definitions.hex_f3.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummableExpNegTraceTotallyPositiveFractionalIdea
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Complex
open scoped nonZeroDivisors
open GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization
noncomputable section
open GlobalTheory GlobalTheory.LatExpSum

theorem GlobalTheory.LatExpSum.summable_exp_neg_abs {ε : ℝ} (hε : 0 < ε) : Summable fun n : ℤ => Real.exp (-ε * |(n : ℝ)|) := by sorry
