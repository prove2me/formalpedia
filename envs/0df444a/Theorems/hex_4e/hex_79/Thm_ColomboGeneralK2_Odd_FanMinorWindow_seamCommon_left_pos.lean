-- Prove2me | Theorems.hex_4e.hex_79.Thm_ColomboGeneralK2_Odd_FanMinorWindow_seamCommon_left_pos
-- name    : ColomboGeneralK2.Odd.FanMinorWindow.seamCommon_left_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:52:44.730578+00:00
-- url     : https://prove2.me/theorems/4e795f6b-3148-4215-801e-6036d3dbc521
-- title:
--   Fan Minor Window: seam Common left pos
-- statement:
--   On a selected left point, every common factor has positive sign.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanSmallSeam.lean#L580-L609
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanSmallSeam.lean#L580-L609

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

theorem ColomboGeneralK2.Odd.FanMinorWindow.seamCommon_left_pos (W : FanMinorWindow D) (hq0 : 0 < W.q)
    (hsupp : DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D)
      W.fanRows W.fanCols) (t : Fin W.ell) :
    0 < W.seamCommon hq0
      (D.s ⟨m - W.ell + (t : Nat), by
        have := W.ell_le
        have := t.isLt
        omega⟩) := by sorry
