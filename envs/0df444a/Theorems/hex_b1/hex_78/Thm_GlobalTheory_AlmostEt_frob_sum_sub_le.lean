-- Prove2me | Theorems.hex_b1.hex_78.Thm_GlobalTheory_AlmostEt_frob_sum_sub_le
-- name    : GlobalTheory.AlmostEt.frob_sum_sub_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:10:01.587153+00:00
-- url     : https://prove2.me/theorems/b17868fb-b09b-5291-b650-df2b23342e1b
-- title:
--   Almost Et: frob sum sub le
-- statement:
--   The Almost Et construction uses the frob sum sub le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ValuationFrobeniusSumSubLeNatCastPrime.lean#L9-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ValuationFrobeniusSumSubLeNatCastPrime.lean#L9-L42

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

theorem GlobalTheory.AlmostEt.frob_sum_sub_le (L : Type) [Field L] (v : Valuation L ℝ≥0) (p : ℕ) (hp : p.Prime)
    (ι : Type) (s : Finset ι) (x : ι → L) (hx : ∀ i ∈ s, v (x i) ≤ 1) :
    v ((∑ i ∈ s, x i) ^ p - ∑ i ∈ s, x i ^ p) ≤ v (p : L) := by sorry
