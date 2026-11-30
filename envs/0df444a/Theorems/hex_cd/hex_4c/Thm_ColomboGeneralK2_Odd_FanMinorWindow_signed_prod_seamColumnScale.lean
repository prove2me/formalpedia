-- Prove2me | Theorems.hex_cd.hex_4c.Thm_ColomboGeneralK2_Odd_FanMinorWindow_signed_prod_seamColumnScale
-- name    : ColomboGeneralK2.Odd.FanMinorWindow.signed_prod_seamColumnScale
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:52:51.864704+00:00
-- url     : https://prove2.me/theorems/cd4ca615-903e-5ce4-abba-5f5b17fe180e
-- title:
--   Fan Minor Window: signed prod seam Column Scale
-- statement:
--   The block-rotation sign cancels the accumulated right-column sign.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanSmallSeam.lean#L811-L828
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanSmallSeam.lean#L811-L828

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

theorem ColomboGeneralK2.Odd.FanMinorWindow.signed_prod_seamColumnScale (W : FanMinorWindow D)
    (hq0 : 0 < W.q) (hq : W.q ≤ m - 1) :
    ((Equiv.Perm.sign W.seamBlockRotate : ℤˣ) : ℝ) *
        (∏ t : Fin W.q, W.seamColumnScale hq0 t) =
      ∏ t : Fin W.q, W.seamPositiveScale hq0 t := by sorry
