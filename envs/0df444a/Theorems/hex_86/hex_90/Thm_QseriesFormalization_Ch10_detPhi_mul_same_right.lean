-- Prove2me | Theorems.hex_86.hex_90.Thm_QseriesFormalization_Ch10_detPhi_mul_same_right
-- name    : QseriesFormalization.Ch10.detPhi_mul_same_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:16:47.511275+00:00
-- url     : https://prove2.me/theorems/86904feb-f7f2-5509-be22-114a9e414009
-- title:
--   Ch10: det Phi mul same right
-- statement:
--   The Ch10 construction uses the det Phi mul same right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeClassDistinct.lean#L17-L20
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeClassDistinct.lean#L17-L20

import Definitions.hex_84.hex_2b.Def_QseriesFormalization_Ch10_PrimeClassBridge
import Mathlib.Tactic
import Definitions.hex_e2.hex_10.Def_QseriesFormalization_Ch10_PrimeClassDistinct
import Theorems.hex_95.hex_d7.Thm_QseriesFormalization_Ch10_PrimeFinAtom_norm

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.detPhi_mul_same_right (x u : PhiInt) :
    detPhi x (u * x) = u.b * PhiInt.norm x := by sorry
