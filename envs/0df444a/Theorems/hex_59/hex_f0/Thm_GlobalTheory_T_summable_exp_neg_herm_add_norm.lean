-- Prove2me | Theorems.hex_59.hex_f0.Thm_GlobalTheory_T_summable_exp_neg_herm_add_norm
-- name    : GlobalTheory.T.summable_exp_neg_herm_add_norm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:35:55.862226+00:00
-- url     : https://prove2.me/theorems/59f00ca3-79e1-41fc-bfe3-909dc0ea7246
-- title:
--   T: summable exp neg herm add norm
-- statement:
--   The T construction uses the summable exp neg herm add norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SummableExpNegHermStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SummableExpNegHermStatement.lean#L8-L9

import Mathlib
import Definitions.hex_3f.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SummableExpNegHerm
import Definitions.hex_08.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsPosHermFormV
import Definitions.hex_8c.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IntMIffInt
import Definitions.hex_1f.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SummableExpNegHermStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex MeasureTheory GlobalTheory.UnitaryTheta
open scoped BigOperators ComplexConjugate Real Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.summable_exp_neg_herm_add_norm : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] (H : Sesq V), IsPosHerm H → ∀ (Λ : AddSubgroup V) [DiscreteTopology Λ] (C : ℝ), Summable (fun x : Λ => Real.exp (-(π / 2) * (H x x).re + C * ‖(x : V)‖)) := by sorry
