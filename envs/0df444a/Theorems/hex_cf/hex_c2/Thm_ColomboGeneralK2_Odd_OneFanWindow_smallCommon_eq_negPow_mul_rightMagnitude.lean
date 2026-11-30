-- Prove2me | Theorems.hex_cf.hex_c2.Thm_ColomboGeneralK2_Odd_OneFanWindow_smallCommon_eq_negPow_mul_rightMagnitude
-- name    : ColomboGeneralK2.Odd.OneFanWindow.smallCommon_eq_negPow_mul_rightMagnitude
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:53:36.966885+00:00
-- url     : https://prove2.me/theorems/cfc2d348-bbff-5d01-9689-eb05acc786df
-- title:
--   One Fan Window: small Common eq neg Pow mul right Magnitude
-- statement:
--   Reversing all common-factor differences records their exact sign.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOneFanMinors.lean#L683-L690
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOneFanMinors.lean#L683-L690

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

theorem ColomboGeneralK2.Odd.OneFanWindow.smallCommon_eq_negPow_mul_rightMagnitude (W : OneFanWindow D)
    (_hq : W.q ≤ m - 1) (y : ℝ) :
    W.smallCommon y = (-1 : ℝ) ^ (m - 1 - W.q) *
      W.smallCommonRightMagnitude y := by sorry
