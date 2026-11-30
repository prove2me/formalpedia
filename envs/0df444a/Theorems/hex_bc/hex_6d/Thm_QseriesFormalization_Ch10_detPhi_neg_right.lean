-- Prove2me | Theorems.hex_bc.hex_6d.Thm_QseriesFormalization_Ch10_detPhi_neg_right
-- name    : QseriesFormalization.Ch10.detPhi_neg_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:01:15.043366+00:00
-- url     : https://prove2.me/theorems/bc6dafc5-5ac5-55df-ab82-f90144c2eed8
-- title:
--   Ch10: det Phi neg right
-- statement:
--   The Ch10 construction uses the det Phi neg right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeClassDistinct.lean#L22-L25
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeClassDistinct.lean#L22-L25

import Definitions.hex_84.hex_2b.Def_QseriesFormalization_Ch10_PrimeClassBridge
import Mathlib.Tactic
import Definitions.hex_e2.hex_10.Def_QseriesFormalization_Ch10_PrimeClassDistinct
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.detPhi_neg_right (x y : PhiInt) :
    detPhi x (-y) = -detPhi x y := by sorry
