-- Prove2me | Theorems.hex_49.hex_e4.Thm_ColomboGeneralK2_Odd_FanMinorWindow_leftOneFan_diagonalSupported
-- name    : ColomboGeneralK2.Odd.FanMinorWindow.leftOneFan_diagonalSupported
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:54:14.821319+00:00
-- url     : https://prove2.me/theorems/49e49237-8fd0-539a-a13f-d78849fbdb30
-- title:
--   Fan Minor Window: left One Fan diagonal Supported
-- statement:
--   Diagonal support of the left block of a fan window transports to its
--   one-fan presentation (in particular when the right block is empty).
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanLargeSeam.lean#L533-L552
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanLargeSeam.lean#L533-L552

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

theorem ColomboGeneralK2.Odd.FanMinorWindow.leftOneFan_diagonalSupported (W : FanMinorWindow D)
    (hsupp : DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D)
      W.fanRows W.fanCols) :
    DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D)
      W.leftOneFan.rows W.leftOneFan.cols := by sorry
