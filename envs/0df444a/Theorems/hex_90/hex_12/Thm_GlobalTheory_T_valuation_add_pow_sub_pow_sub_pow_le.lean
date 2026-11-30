-- Prove2me | Theorems.hex_90.hex_12.Thm_GlobalTheory_T_valuation_add_pow_sub_pow_sub_pow_le
-- name    : GlobalTheory.T.valuation_add_pow_sub_pow_sub_pow_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:23:02.047848+00:00
-- url     : https://prove2.me/theorems/90125201-7f0b-5dcf-b4a9-66a06aa01bf0
-- title:
--   T: valuation add pow sub pow sub pow le
-- statement:
--   The T construction uses the valuation add pow sub pow sub pow le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ValuationAddPowSubLeStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ValuationAddPowSubLeStatement.lean#L7-L8

import Mathlib
import Definitions.hex_0f.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationAddPowSubLe
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_00.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationAddPowSubLeStatement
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

theorem GlobalTheory.T.valuation_add_pow_sub_pow_sub_pow_le : ∀ (L : Type) [Field L] (v : Valuation L ℝ≥0) (p : ℕ), p.Prime → ∀ y β : L, v ((y + β) ^ p - y ^ p - β ^ p) ≤ v (p : L) * v β * (max (v y) (v β)) ^ (p - 1) := by sorry
