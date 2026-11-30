-- Prove2me | Theorems.hex_d7.hex_d1.Thm_GlobalTheory_UnitaryTheta_GaussSumm_summable_exp_neg_herm
-- name    : GlobalTheory.UnitaryTheta.GaussSumm.summable_exp_neg_herm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:18:33.895113+00:00
-- url     : https://prove2.me/theorems/d7d1d18b-4e01-573b-bea0-01abdf0bce3c
-- title:
--   Gauss Summ: summable exp neg herm
-- statement:
--   The Gauss Summ construction uses the summable exp neg herm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SummableExpNegHerm.lean#L64-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SummableExpNegHerm.lean#L64-L81

import Mathlib
import Definitions.hex_08.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsPosHermFormV
import Definitions.hex_8c.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IntMIffInt
import Definitions.hex_3f.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SummableExpNegHerm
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
open GlobalTheory GlobalTheory.UnitaryTheta GlobalTheory.UnitaryTheta.GaussSumm

theorem GlobalTheory.UnitaryTheta.GaussSumm.summable_exp_neg_herm : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] (H : Sesq V), IsPosHerm H → ∀ (Λ : AddSubgroup V) [DiscreteTopology Λ] (C : ℝ), Summable (fun x : Λ => Real.exp (-(π / 2) * (H x x).re + C * ‖(x : V)‖)) := by sorry
