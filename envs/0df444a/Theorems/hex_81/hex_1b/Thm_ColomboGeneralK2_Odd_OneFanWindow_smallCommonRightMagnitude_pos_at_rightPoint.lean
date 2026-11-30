-- Prove2me | Theorems.hex_81.hex_1b.Thm_ColomboGeneralK2_Odd_OneFanWindow_smallCommonRightMagnitude_pos_at_rightPoint
-- name    : ColomboGeneralK2.Odd.OneFanWindow.smallCommonRightMagnitude_pos_at_rightPoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:53:38.586896+00:00
-- url     : https://prove2.me/theorems/811bbe51-171a-5581-a522-b4b5c01af600
-- title:
--   One Fan Window: small Common Right Magnitude pos at right Point
-- statement:
--   The sign-free common factor is strictly positive at each selected right
--   point of a supported small window.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOneFanMinors.lean#L694-L726
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOneFanMinors.lean#L694-L726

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

theorem ColomboGeneralK2.Odd.OneFanWindow.smallCommonRightMagnitude_pos_at_rightPoint (W : OneFanWindow D)
    (hside : W.side = .right) (hq : W.q ≤ m - 1)
    (hsupp : DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D)
      W.rows W.cols) (p : Fin W.q) :
    0 < W.smallCommonRightMagnitude (W.rightPoints p) := by sorry
