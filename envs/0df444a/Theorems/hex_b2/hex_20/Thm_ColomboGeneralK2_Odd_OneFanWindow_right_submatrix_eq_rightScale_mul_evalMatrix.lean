-- Prove2me | Theorems.hex_b2.hex_20.Thm_ColomboGeneralK2_Odd_OneFanWindow_right_submatrix_eq_rightScale_mul_evalMatrix
-- name    : ColomboGeneralK2.Odd.OneFanWindow.right_submatrix_eq_rightScale_mul_evalMatrix
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:53:43.650591+00:00
-- url     : https://prove2.me/theorems/b2208d8d-6ee7-5dbe-aa52-1d5bdb8cfa3d
-- title:
--   One Fan Window: right submatrix eq right Scale mul eval Matrix
-- statement:
--   Matrix form of the complete right small-window reduction: the raw block
--   is a column scaling of the positive sliding-root evaluation matrix.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOneFanMinors.lean#L776-L794
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOneFanMinors.lean#L776-L794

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

theorem ColomboGeneralK2.Odd.OneFanWindow.right_submatrix_eq_rightScale_mul_evalMatrix (W : OneFanWindow D)
    (hside : W.side = .right) (hq : W.q ≤ m - 1)
    (hsupp : DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D)
      W.rows W.cols) :
    (twoFanCoefficientMatrix D).submatrix W.rows W.cols =
      Matrix.of (fun v p ↦ W.rightScale p *
        OddSlidingRootBasis.evalMatrix W.q W.smallA W.smallB W.rightPoints v p) := by sorry
