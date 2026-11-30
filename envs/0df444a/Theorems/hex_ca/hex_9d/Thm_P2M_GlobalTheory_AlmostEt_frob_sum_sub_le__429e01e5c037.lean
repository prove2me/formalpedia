-- Prove2me | Theorems.hex_ca.hex_9d.Thm_P2M_GlobalTheory_AlmostEt_frob_sum_sub_le__429e01e5c037
-- name    : P2M_GlobalTheory_AlmostEt_frob_sum_sub_le__429e01e5c037
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:09:55.618348+00:00
-- url     : https://prove2.me/theorems/ca9dd41f-5acd-5181-903f-1db0d6e0f1ac
-- title:
--   P2 M Global Theory Almost Et frob sum sub le  429e01e5c037: P2 M Global Theory Almost Et frob sum sub le  429e01e5c037
-- statement:
--   The P2 M Global Theory Almost Et frob sum sub le  429e01e5c037 construction uses the P2 M Global Theory Almost Et frob sum sub le  429e01e5c037 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ValuationFrobeniusSumSubLeNatCastPrime.lean#L44-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ValuationFrobeniusSumSubLeNatCastPrime.lean#L44-L47

import Mathlib
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_1d.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationFrobeniusSumSubLeNatCastPrime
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
open GlobalTheory GlobalTheory.AlmostEt

theorem P2M_GlobalTheory_AlmostEt_frob_sum_sub_le__429e01e5c037 : ∀ (L : Type) [Field L] (v : Valuation L ℝ≥0) (p : ℕ), p.Prime →
    ∀ (ι : Type) (s : Finset ι) (x : ι → L), (∀ i ∈ s, v (x i) ≤ 1) →
      v ((∑ i ∈ s, x i) ^ p - ∑ i ∈ s, x i ^ p) ≤ v (p : L) := by sorry

alias «GlobalTheory».«AlmostEt».«frob_sum_sub_le'» := P2M_GlobalTheory_AlmostEt_frob_sum_sub_le__429e01e5c037
