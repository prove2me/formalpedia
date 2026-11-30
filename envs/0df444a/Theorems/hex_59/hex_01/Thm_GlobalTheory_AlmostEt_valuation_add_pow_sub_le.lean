-- Prove2me | Theorems.hex_59.hex_01.Thm_GlobalTheory_AlmostEt_valuation_add_pow_sub_le
-- name    : GlobalTheory.AlmostEt.valuation_add_pow_sub_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:13:58.209977+00:00
-- url     : https://prove2.me/theorems/59019c13-e293-5a4c-b30e-b3efa2126f88
-- title:
--   Almost Et: valuation add pow sub le
-- statement:
--   The Almost Et construction uses the valuation add pow sub le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ValuationAddPowSubLe.lean#L16-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ValuationAddPowSubLe.lean#L16-L41

import Mathlib
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_0f.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationAddPowSubLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.AlmostEt
open scoped NNReal

theorem GlobalTheory.AlmostEt.valuation_add_pow_sub_le (L : Type) [Field L] (v : Valuation L ℝ≥0) (p : ℕ)
    (hp : p.Prime) (y β : L) :
    v ((y + β) ^ p - y ^ p - β ^ p) ≤ v (p : L) * v β * (max (v y) (v β)) ^ (p - 1) := by sorry
