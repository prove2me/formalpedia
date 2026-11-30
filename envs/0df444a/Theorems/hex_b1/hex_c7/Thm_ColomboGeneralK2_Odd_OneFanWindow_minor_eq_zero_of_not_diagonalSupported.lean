-- Prove2me | Theorems.hex_b1.hex_c7.Thm_ColomboGeneralK2_Odd_OneFanWindow_minor_eq_zero_of_not_diagonalSupported
-- name    : ColomboGeneralK2.Odd.OneFanWindow.minor_eq_zero_of_not_diagonalSupported
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:45:31.952482+00:00
-- url     : https://prove2.me/theorems/b1c7e06c-72a3-5a01-9901-5362922087ce
-- title:
--   One Fan Window: minor eq zero of not diagonal Supported
-- statement:
--   A one-fan minor outside its exact diagonal-support condition is zero.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOneFanMinors.lean#L258-L263
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOneFanMinors.lean#L258-L263

import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
import Definitions.hex_b9.hex_e3.Def_ColomboGeneralK2_OddSlidingRootBasis
import Definitions.hex_6e.hex_fe.Def_ColomboGeneralK2_OddOneFanMinors
set_option autoImplicit true
open scoped BigOperators
open Finset Matrix Polynomial
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.OneFanWindow
variable {m : Nat} {D : TwoFanData m}

theorem ColomboGeneralK2.Odd.OneFanWindow.minor_eq_zero_of_not_diagonalSupported (W : OneFanWindow D)
    (h : ¬ DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D) W.rows W.cols) :
    W.minor = 0 := by sorry
