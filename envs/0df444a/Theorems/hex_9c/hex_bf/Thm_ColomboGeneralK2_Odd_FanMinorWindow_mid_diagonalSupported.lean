-- Prove2me | Theorems.hex_9c.hex_bf.Thm_ColomboGeneralK2_Odd_FanMinorWindow_mid_diagonalSupported
-- name    : ColomboGeneralK2.Odd.FanMinorWindow.mid_diagonalSupported
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:29:17.659365+00:00
-- url     : https://prove2.me/theorems/9cbfe4a1-1154-5401-ac7b-9a12fd909f40
-- title:
--   Fan Minor Window: mid diagonal Supported
-- statement:
--   The common middle neighbour remains diagonally supported.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanCondensationSupport.lean#L115-L151
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanCondensationSupport.lean#L115-L151

import Definitions.hex_42.hex_88.Def_ColomboGeneralK2_OddTwoFanWidthOne
import Definitions.hex_88.hex_7a.Def_ColomboGeneralK2_OddTwoFanWindowDJ
import Definitions.hex_ad.hex_17.Def_ColomboGeneralK2_OddTwoFanCondensationSupport
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.FanMinorWindow
variable {m : Nat} {D : TwoFanData m}

theorem ColomboGeneralK2.Odd.FanMinorWindow.mid_diagonalSupported (W : FanMinorWindow D)
    (hell2 : 1 < W.ell) (hb2 : 1 < W.b)
    (hsupp : DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D)
      W.fanRows W.fanCols) :
    DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D)
      (W.mid (by omega) (by omega)).fanRows
      (W.mid (by omega) (by omega)).fanCols := by sorry
