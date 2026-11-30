-- Prove2me | Theorems.hex_89.hex_64.Thm_QseriesFormalization_Ch10_negOnePowInt_eq_one_or_neg_one
-- name    : QseriesFormalization.Ch10.negOnePowInt_eq_one_or_neg_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T20:25:48.629517+00:00
-- url     : https://prove2.me/theorems/8964eed6-f045-53b0-9f48-854388027308
-- title:
--   Ch10: neg One Pow Int eq one or neg one
-- statement:
--   The Ch10 construction uses the neg One Pow Int eq one or neg one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeBridge.lean#L62-L65
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeBridge.lean#L62-L65

import Definitions.hex_fd.hex_19.Def_QseriesFormalization_Ch10_SignCoherence
import Definitions.hex_20.hex_56.Def_QseriesFormalization_Ch10_NormTheta_Coeff
import Definitions.hex_e5.hex_48.Def_QseriesFormalization_Ch10_SplitPrime
import Definitions.hex_d5.hex_79.Def_QseriesFormalization_Ch10_PrimeBridge
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.negOnePowInt_eq_one_or_neg_one (n : Int) :
    negOnePowInt n = 1 ∨ negOnePowInt n = -1 := by sorry
