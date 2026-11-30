-- Prove2me | Theorems.hex_d5.hex_4a.Thm_ColomboGeneralK2_Odd_OneFanWindow_fullSlidingMatrix_eq_smallCommon_mul_evalMatrix_right
-- name    : ColomboGeneralK2.Odd.OneFanWindow.fullSlidingMatrix_eq_smallCommon_mul_evalMatrix_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:33:42.037562+00:00
-- url     : https://prove2.me/theorems/d54ac14a-065a-5f55-950e-78863a99a3c3
-- title:
--   One Fan Window: full Sliding Matrix eq small Common mul eval Matrix right
-- statement:
--   Matrix form of the full sliding decomposition at the selected right
--   points.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOneFanMinors.lean#L730-L738
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOneFanMinors.lean#L730-L738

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

theorem ColomboGeneralK2.Odd.OneFanWindow.fullSlidingMatrix_eq_smallCommon_mul_evalMatrix_right
    (W : OneFanWindow D) (hq : W.q ≤ m - 1) :
    Matrix.of (fun v p ↦ fullSlidingAt D (W.rows v) (W.rightPoints p)) =
      Matrix.of (fun v p ↦ W.smallCommon (W.rightPoints p) *
        OddSlidingRootBasis.evalMatrix W.q W.smallA W.smallB W.rightPoints v p) := by sorry
