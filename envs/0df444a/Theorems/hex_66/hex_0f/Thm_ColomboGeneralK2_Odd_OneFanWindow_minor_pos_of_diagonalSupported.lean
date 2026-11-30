-- Prove2me | Theorems.hex_66.hex_0f.Thm_ColomboGeneralK2_Odd_OneFanWindow_minor_pos_of_diagonalSupported
-- name    : ColomboGeneralK2.Odd.OneFanWindow.minor_pos_of_diagonalSupported
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:45:54.269572+00:00
-- url     : https://prove2.me/theorems/660f1a6b-c6ec-52e0-bac5-eeb269c980dd
-- title:
--   One Fan Window: minor pos of diagonal Supported
-- statement:
--   Every diagonally supported one-fan solid minor is positive, including
--   the full order endpoint omitted by the small sliding-root theorem.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanLargeSeam.lean#L484-L523
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanLargeSeam.lean#L484-L523

import Definitions.hex_ad.hex_17.Def_ColomboGeneralK2_OddTwoFanCondensationSupport
import Definitions.hex_4f.hex_eb.Def_ColomboGeneralK2_OddTwoFanSmallSeam
import Definitions.hex_6e.hex_fe.Def_ColomboGeneralK2_OddOneFanMinors
import Definitions.hex_ae.hex_95.Def_ColomboGeneralK2_OddTwoFanLargeSeam
set_option autoImplicit true
open scoped BigOperators
open Finset Matrix
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.OneFanWindow
variable {m : Nat} {D : TwoFanData m}

theorem ColomboGeneralK2.Odd.OneFanWindow.minor_pos_of_diagonalSupported (W : OneFanWindow D)
    (hsupp : DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D)
      W.rows W.cols) : 0 < W.minor := by sorry
