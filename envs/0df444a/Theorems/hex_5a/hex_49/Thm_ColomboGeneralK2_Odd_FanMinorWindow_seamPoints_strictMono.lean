-- Prove2me | Theorems.hex_5a.hex_49.Thm_ColomboGeneralK2_Odd_FanMinorWindow_seamPoints_strictMono
-- name    : ColomboGeneralK2.Odd.FanMinorWindow.seamPoints_strictMono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:52:29.863426+00:00
-- url     : https://prove2.me/theorems/5a49f7e2-c693-46a1-9bbc-98625e513a27
-- title:
--   Fan Minor Window: seam Points strict Mono
-- statement:
--   The determinant-point order: selected right knots first, then selected
--   left knots.  This is precisely the order required by the positive
--   Vandermonde factor in `OddSlidingRootBasis`.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanSmallSeam.lean#L460-L505
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanSmallSeam.lean#L460-L505

import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
import Definitions.hex_b9.hex_e3.Def_ColomboGeneralK2_OddSlidingRootBasis
import Definitions.hex_4f.hex_eb.Def_ColomboGeneralK2_OddTwoFanSmallSeam
set_option autoImplicit true
open scoped BigOperators
open Finset Matrix Polynomial
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.FanMinorWindow
variable {m : Nat} {D : TwoFanData m}

theorem ColomboGeneralK2.Odd.FanMinorWindow.seamPoints_strictMono (W : FanMinorWindow D)
    (hell : 0 < W.ell) (hb : 0 < W.b) (hq : W.q ≤ m - 1)
    (hsupp : DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D)
      W.fanRows W.fanCols) : StrictMono W.seamPoints := by sorry
