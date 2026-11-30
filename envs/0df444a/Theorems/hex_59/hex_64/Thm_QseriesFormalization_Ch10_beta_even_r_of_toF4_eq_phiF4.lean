-- Prove2me | Theorems.hex_59.hex_64.Thm_QseriesFormalization_Ch10_beta_even_r_of_toF4_eq_phiF4
-- name    : QseriesFormalization.Ch10.beta_even_r_of_toF4_eq_phiF4
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:40:16.883042+00:00
-- url     : https://prove2.me/theorems/59645d99-c335-5386-91a7-387dc0a52151
-- title:
--   Ch10: beta even r of to F4 eq phi F4
-- statement:
--   If `beta k r` is congruent to `phi` modulo two, then `r` is even.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_SignCoherence.lean#L92-L99
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_SignCoherence.lean#L92-L99

import Definitions.hex_b1.hex_e0.Def_QseriesFormalization_Ch10_OneAtom
import Definitions.hex_cc.hex_fa.Def_QseriesFormalization_Ch10_F4
import Definitions.hex_fd.hex_19.Def_QseriesFormalization_Ch10_SignCoherence
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.beta_even_r_of_toF4_eq_phiF4 (k r : Int)
    (h : toF4 (beta k r) = phiF4) : Even r := by sorry
