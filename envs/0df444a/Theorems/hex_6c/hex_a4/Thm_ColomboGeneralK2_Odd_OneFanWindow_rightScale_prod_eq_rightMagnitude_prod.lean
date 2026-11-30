-- Prove2me | Theorems.hex_6c.hex_a4.Thm_ColomboGeneralK2_Odd_OneFanWindow_rightScale_prod_eq_rightMagnitude_prod
-- name    : ColomboGeneralK2.Odd.OneFanWindow.rightScale_prod_eq_rightMagnitude_prod
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:53:42.938913+00:00
-- url     : https://prove2.me/theorems/6ca4c49b-3bc5-5eb6-92c9-fa5af1db4af1
-- title:
--   One Fan Window: right Scale prod eq right Magnitude prod
-- statement:
--   The product of the right column scalars has no residual sign.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOneFanMinors.lean#L746-L772
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOneFanMinors.lean#L746-L772

import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
import Definitions.hex_b9.hex_e3.Def_ColomboGeneralK2_OddSlidingRootBasis
import Definitions.hex_6e.hex_fe.Def_ColomboGeneralK2_OddOneFanMinors
set_option autoImplicit true
open scoped BigOperators
open Finset Matrix Polynomial
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.OneFanWindow
variable {m : Nat} {D : TwoFanData m}

theorem ColomboGeneralK2.Odd.OneFanWindow.rightScale_prod_eq_rightMagnitude_prod (W : OneFanWindow D)
    (hqpos : 0 < W.q) (hq : W.q ≤ m - 1) :
    (Finset.univ.prod W.rightScale) =
      Finset.univ.prod (fun p ↦ W.smallCommonRightMagnitude (W.rightPoints p)) := by sorry
