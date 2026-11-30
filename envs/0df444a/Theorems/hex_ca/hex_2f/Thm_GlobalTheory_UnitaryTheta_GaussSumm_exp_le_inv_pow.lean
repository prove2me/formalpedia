-- Prove2me | Theorems.hex_ca.hex_2f.Thm_GlobalTheory_UnitaryTheta_GaussSumm_exp_le_inv_pow
-- name    : GlobalTheory.UnitaryTheta.GaussSumm.exp_le_inv_pow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:18:33.360684+00:00
-- url     : https://prove2.me/theorems/ca2f1d5a-0480-51d0-b02b-f673dc3d72b5
-- title:
--   Gauss Summ: exp le inv pow
-- statement:
--   The Gauss Summ construction uses the exp le inv pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SummableExpNegHerm.lean#L50-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SummableExpNegHerm.lean#L50-L62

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

theorem GlobalTheory.UnitaryTheta.GaussSumm.exp_le_inv_pow {a : ℝ} (ha : 0 < a) (C : ℝ) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    Real.exp (-(a * t ^ 2) + C * t) ≤ (k.factorial * Real.exp ((C + 1) ^ 2 / (4 * a))) * t⁻¹ ^ k := by sorry
