-- Prove2me | Theorems.hex_7b.hex_82.Thm_QseriesFormalization_Ch10_negOnePowInt_odd
-- name    : QseriesFormalization.Ch10.negOnePowInt_odd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T19:05:14.399038+00:00
-- url     : https://prove2.me/theorems/7b82061f-2384-4293-957a-af97b2a25ce7
-- title:
--   Ch10: neg One Pow Int odd
-- statement:
--   The Ch10 construction uses the neg One Pow Int odd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_NormTheta_Defs.lean#L112-L113
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_NormTheta_Defs.lean#L112-L113

import Mathlib.Tactic
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Ring.Int.Parity
import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.negOnePowInt_odd {n : Int} (h : n % 2 ≠ 0) :
    negOnePowInt n = -1 := by sorry
