-- Prove2me | Theorems.hex_64.hex_ca.Thm_ColomboGeneralK2_Odd_FanMinorWindow_seamSliding_eq_common_mul_slidingRoot
-- name    : ColomboGeneralK2.Odd.FanMinorWindow.seamSliding_eq_common_mul_slidingRoot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:51:59.037139+00:00
-- url     : https://prove2.me/theorems/64ca0628-f2cf-570c-a48f-d7f36b793a01
-- title:
--   Fan Minor Window: seam Sliding eq common mul sliding Root
-- statement:
--   The full degree-`m-2` product is the common tail times the genuine
--   order-`q` sliding-root polynomial.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanSmallSeam.lean#L182-L214
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanSmallSeam.lean#L182-L214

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

theorem ColomboGeneralK2.Odd.FanMinorWindow.seamSliding_eq_common_mul_slidingRoot (W : FanMinorWindow D)
    (hq0 : 0 < W.q) (hq : W.q ≤ m - 1) (v : Fin W.q) (y : ℝ) :
    W.seamSliding v y = W.seamCommon hq0 y *
      (OddSlidingRootBasis.slidingRoot W.q W.seamA W.seamB v).eval y := by sorry
