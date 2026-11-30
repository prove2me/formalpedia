-- Prove2me | Theorems.hex_7e.hex_29.Thm_ColomboGeneralK2_Odd_FanMinorWindow_tl_diagonalSupported_general
-- name    : ColomboGeneralK2.Odd.FanMinorWindow.tl_diagonalSupported_general
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:54:10.706056+00:00
-- url     : https://prove2.me/theorems/7e29179d-1083-4182-ad1d-5f3edd4ff229
-- title:
--   Fan Minor Window: tl diagonal Supported general
-- statement:
--   Diagonal support is inherited by the top-left deletion, including the
--   boundary case `b=1` where the neighbour becomes left-only.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanLargeSeam.lean#L109-L133
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanLargeSeam.lean#L109-L133

import Definitions.hex_ad.hex_17.Def_ColomboGeneralK2_OddTwoFanCondensationSupport
import Definitions.hex_4f.hex_eb.Def_ColomboGeneralK2_OddTwoFanSmallSeam
import Definitions.hex_6e.hex_fe.Def_ColomboGeneralK2_OddOneFanMinors
import Definitions.hex_ae.hex_95.Def_ColomboGeneralK2_OddTwoFanLargeSeam
set_option autoImplicit true
open scoped BigOperators
open Finset Matrix
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.FanMinorWindow
variable {m : Nat} {D : TwoFanData m}

theorem ColomboGeneralK2.Odd.FanMinorWindow.tl_diagonalSupported_general (W : FanMinorWindow D)
    (hb : 0 < W.b)
    (hsupp : DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D)
      W.fanRows W.fanCols) :
    DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D)
      (W.tl hb).fanRows (W.tl hb).fanCols := by sorry
