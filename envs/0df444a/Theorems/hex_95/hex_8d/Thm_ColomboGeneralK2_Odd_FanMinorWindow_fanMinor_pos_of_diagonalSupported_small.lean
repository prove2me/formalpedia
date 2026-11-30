-- Prove2me | Theorems.hex_95.hex_8d.Thm_ColomboGeneralK2_Odd_FanMinorWindow_fanMinor_pos_of_diagonalSupported_small
-- name    : ColomboGeneralK2.Odd.FanMinorWindow.fanMinor_pos_of_diagonalSupported_small
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:45:38.127223+00:00
-- url     : https://prove2.me/theorems/958d3b41-88b8-5a4d-a121-0db8e2842e22
-- title:
--   Fan Minor Window: fan Minor pos of diagonal Supported small
-- statement:
--   Strict positivity of every supported genuine two-sided small seam.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanSmallSeam.lean#L831-L870
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanSmallSeam.lean#L831-L870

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

theorem ColomboGeneralK2.Odd.FanMinorWindow.fanMinor_pos_of_diagonalSupported_small (W : FanMinorWindow D)
    (hell : 0 < W.ell) (hb : 0 < W.b) (hq : W.q ≤ m - 1)
    (hsupp : DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D)
      W.fanRows W.fanCols) :
    0 < W.fanMinor := by sorry
