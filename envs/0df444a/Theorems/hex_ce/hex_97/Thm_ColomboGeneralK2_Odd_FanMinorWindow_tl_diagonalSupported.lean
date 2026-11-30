-- Prove2me | Theorems.hex_ce.hex_97.Thm_ColomboGeneralK2_Odd_FanMinorWindow_tl_diagonalSupported
-- name    : ColomboGeneralK2.Odd.FanMinorWindow.tl_diagonalSupported
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:48:24.683995+00:00
-- url     : https://prove2.me/theorems/ce970756-08b1-449e-857e-b71cf8366d1f
-- title:
--   Fan Minor Window: tl diagonal Supported
-- statement:
--   The top-left neighbour remains diagonally supported.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanCondensationSupport.lean#L81-L92
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanCondensationSupport.lean#L81-L92

import Definitions.hex_42.hex_88.Def_ColomboGeneralK2_OddTwoFanWidthOne
import Definitions.hex_88.hex_7a.Def_ColomboGeneralK2_OddTwoFanWindowDJ
import Definitions.hex_ad.hex_17.Def_ColomboGeneralK2_OddTwoFanCondensationSupport
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.FanMinorWindow
variable {m : Nat} {D : TwoFanData m}

theorem ColomboGeneralK2.Odd.FanMinorWindow.tl_diagonalSupported (W : FanMinorWindow D)
    (hell : 0 < W.ell) (hb2 : 1 < W.b)
    (hsupp : DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D)
      W.fanRows W.fanCols) :
    DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D)
      (W.tl (by omega)).fanRows (W.tl (by omega)).fanCols := by sorry
