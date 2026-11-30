-- Prove2me | Theorems.hex_cf.hex_fc.Thm_ColomboGeneralK2_Odd_FanMinorWindow_seamRawPoints_blockRotate
-- name    : ColomboGeneralK2.Odd.FanMinorWindow.seamRawPoints_blockRotate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:31:17.43319+00:00
-- url     : https://prove2.me/theorems/cffc8b9d-ab42-40b0-b3d2-1359afdce7ce
-- title:
--   Fan Minor Window: seam Raw Points block Rotate
-- statement:
--   The block rotation really sends natural `[L,R]` point order to the
--   right-first point order.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanSmallSeam.lean#L414-L430
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanSmallSeam.lean#L414-L430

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

theorem ColomboGeneralK2.Odd.FanMinorWindow.seamRawPoints_blockRotate (W : FanMinorWindow D) (hq : 0 < W.q)
    (t : Fin W.q) : W.seamRawPoints (W.seamBlockRotate t) = W.seamPoints t := by sorry
