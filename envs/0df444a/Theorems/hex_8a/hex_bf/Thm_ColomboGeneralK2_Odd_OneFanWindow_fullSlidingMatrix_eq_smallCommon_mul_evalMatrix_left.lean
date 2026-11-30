-- Prove2me | Theorems.hex_8a.hex_bf.Thm_ColomboGeneralK2_Odd_OneFanWindow_fullSlidingMatrix_eq_smallCommon_mul_evalMatrix_left
-- name    : ColomboGeneralK2.Odd.OneFanWindow.fullSlidingMatrix_eq_smallCommon_mul_evalMatrix_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:53:35.276135+00:00
-- url     : https://prove2.me/theorems/8abfa1d2-c28d-5e33-8531-f944cfbfdab5
-- title:
--   One Fan Window: full Sliding Matrix eq small Common mul eval Matrix left
-- statement:
--   Matrix form of the common-factor decomposition at the selected left
--   points.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOneFanMinors.lean#L648-L656
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOneFanMinors.lean#L648-L656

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

theorem ColomboGeneralK2.Odd.OneFanWindow.fullSlidingMatrix_eq_smallCommon_mul_evalMatrix_left
    (W : OneFanWindow D) (hq : W.q ≤ m - 1) :
    Matrix.of (fun v p ↦ fullSlidingAt D (W.rows v) (W.leftPoints p)) =
      Matrix.of (fun v p ↦ W.smallCommon (W.leftPoints p) *
        OddSlidingRootBasis.evalMatrix W.q W.smallA W.smallB W.leftPoints v p) := by sorry
