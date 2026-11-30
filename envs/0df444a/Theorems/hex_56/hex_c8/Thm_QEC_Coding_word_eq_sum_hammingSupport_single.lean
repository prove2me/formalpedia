-- Prove2me | Theorems.hex_56.hex_c8.Thm_QEC_Coding_word_eq_sum_hammingSupport_single
-- name    : QEC.Coding.word_eq_sum_hammingSupport_single
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T19:56:58.388831+00:00
-- url     : https://prove2.me/theorems/56c83db7-a384-4996-a14a-78a04918951e
-- title:
--   Coding: word eq sum hamming Support single
-- statement:
--   The Coding construction uses the word eq sum hamming Support single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/CodeReduction/Classical/Distance.lean#L49-L65
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/CodeReduction/Classical/Distance.lean#L49-L65

import Definitions.hex_8b.hex_09.Def_QEC_Coding_CodeReduction_Classical_Collapse
import Definitions.hex_6e.hex_07.Def_QEC_Coding_ChainComplex_HomotopyDistance
import Definitions.hex_60.hex_fc.Def_QEC_Coding_CodeReduction_Classical_Distance
set_option autoImplicit false
open QEC QEC.Coding
open scoped BigOperators
universe u v w

theorem QEC.Coding.word_eq_sum_hammingSupport_single
    {F : Type u} [Field F] [DecidableEq F]
    {ι : Type v} [Fintype ι] [DecidableEq ι] (x : Word F ι) :
    x = ∑ i ∈ hammingSupport x, Pi.single i (x i) := by sorry
