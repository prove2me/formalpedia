-- Prove2me | Theorems.hex_52.hex_c5.Thm_GlobalTheory_T_valuation_primitiveRoot_sub_one_pow_pred_eq
-- name    : GlobalTheory.T.valuation_primitiveRoot_sub_one_pow_pred_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T16:21:36.636395+00:00
-- url     : https://prove2.me/theorems/52c55040-0207-592a-9ec3-624275286519
-- title:
--   T: valuation primitive Root sub one pow pred eq
-- statement:
--   The T construction uses the valuation primitive Root sub one pow pred eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ValuationSubOnePowEqPrimeStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ValuationSubOnePowEqPrimeStatement.lean#L7-L8

import Mathlib
import Definitions.hex_61.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationSubOnePowEqPrime
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_30.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationSubOnePowEqPrimeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt
open scoped NNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.valuation_primitiveRoot_sub_one_pow_pred_eq : ∀ (L : Type) [Field L] (v : Valuation L ℝ≥0) (p : ℕ), p.Prime → ∀ ζ : L, IsPrimitiveRoot ζ p → v (ζ - 1) ^ (p - 1) = v (p : L) := by sorry
