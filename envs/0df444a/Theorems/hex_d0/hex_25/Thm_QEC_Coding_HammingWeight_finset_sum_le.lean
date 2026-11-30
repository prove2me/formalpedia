-- Prove2me | Theorems.hex_d0.hex_25.Thm_QEC_Coding_HammingWeight_finset_sum_le
-- name    : QEC.Coding.HammingWeight_finset_sum_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T19:56:32.254987+00:00
-- url     : https://prove2.me/theorems/d0259161-598f-4b50-bc89-1dedf9065966
-- title:
--   Coding: Hamming Weight finset sum le
-- statement:
--   The Coding construction uses the Hamming Weight finset sum le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/CodeReduction/Classical/Distance.lean#L36-L47
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/CodeReduction/Classical/Distance.lean#L36-L47

import Definitions.hex_8b.hex_09.Def_QEC_Coding_CodeReduction_Classical_Collapse
import Definitions.hex_6e.hex_07.Def_QEC_Coding_ChainComplex_HomotopyDistance
import Definitions.hex_60.hex_fc.Def_QEC_Coding_CodeReduction_Classical_Distance
set_option autoImplicit false
open QEC QEC.Coding
open scoped BigOperators
universe u v w

theorem QEC.Coding.HammingWeight_finset_sum_le
    {F : Type u} [AddCommGroup F] [DecidableEq F]
    {ι : Type v} [Fintype ι]
    {κ : Type w} (s : Finset κ) (x : κ → Word F ι) :
    HammingWeight (∑ k ∈ s, x k) ≤ ∑ k ∈ s, HammingWeight (x k) := by sorry
