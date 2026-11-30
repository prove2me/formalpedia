-- Prove2me | Theorems.hex_6a.hex_f3.Thm_ColomboGeneralK2_Odd_FanMinorWindow_rightOneFan_diagonalSupported_of_ell_eq_zero
-- name    : ColomboGeneralK2.Odd.FanMinorWindow.rightOneFan_diagonalSupported_of_ell_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:54:22.422997+00:00
-- url     : https://prove2.me/theorems/6af35dc9-80f0-5435-b186-d08efc2e38fb
-- title:
--   Fan Minor Window: right One Fan diagonal Supported of ell eq zero
-- statement:
--   Diagonal support of a right-only fan window transports to its one-fan
--   presentation.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanLargeSeam.lean#L556-L592
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanLargeSeam.lean#L556-L592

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

theorem ColomboGeneralK2.Odd.FanMinorWindow.rightOneFan_diagonalSupported_of_ell_eq_zero (W : FanMinorWindow D)
    (hell0 : W.ell = 0)
    (hsupp : DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D)
      W.fanRows W.fanCols) :
    DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D)
      W.rightOneFan.rows W.rightOneFan.cols := by sorry
