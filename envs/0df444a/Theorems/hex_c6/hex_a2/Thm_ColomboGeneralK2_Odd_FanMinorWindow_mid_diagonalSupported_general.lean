-- Prove2me | Theorems.hex_c6.hex_a2.Thm_ColomboGeneralK2_Odd_FanMinorWindow_mid_diagonalSupported_general
-- name    : ColomboGeneralK2.Odd.FanMinorWindow.mid_diagonalSupported_general
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:53:56.913822+00:00
-- url     : https://prove2.me/theorems/c6a2b1fc-d9ec-5da9-8a7a-85f4a6d0e69f
-- title:
--   Fan Minor Window: mid diagonal Supported general
-- statement:
--   Diagonal support is inherited by the common middle deletion even when
--   one or both remaining fan blocks are empty.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanLargeSeam.lean#L174-L207
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanLargeSeam.lean#L174-L207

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

theorem ColomboGeneralK2.Odd.FanMinorWindow.mid_diagonalSupported_general (W : FanMinorWindow D)
    (hell : 0 < W.ell) (hb : 0 < W.b)
    (hsupp : DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D)
      W.fanRows W.fanCols) :
    DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D)
      (W.mid hell hb).fanRows (W.mid hell hb).fanCols := by sorry
