-- Prove2me | Theorems.hex_d4.hex_05.Thm_ColomboGeneralK2_Odd_OneFanWindow_right_minor_pos_of_small
-- name    : ColomboGeneralK2.Odd.OneFanWindow.right_minor_pos_of_small
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:45:48.67192+00:00
-- url     : https://prove2.me/theorems/d405b720-8cb8-52f6-a1bd-c552e934a527
-- title:
--   One Fan Window: right minor pos of small
-- statement:
--   Strict positivity of every supported nonempty right-only solid minor of
--   order at most `m - 1`.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOneFanMinors.lean#L798-L812
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOneFanMinors.lean#L798-L812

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

theorem ColomboGeneralK2.Odd.OneFanWindow.right_minor_pos_of_small (W : OneFanWindow D)
    (hside : W.side = .right) (hqpos : 0 < W.q) (hq : W.q ≤ m - 1)
    (hsupp : DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D)
      W.rows W.cols) : 0 < W.minor := by sorry
