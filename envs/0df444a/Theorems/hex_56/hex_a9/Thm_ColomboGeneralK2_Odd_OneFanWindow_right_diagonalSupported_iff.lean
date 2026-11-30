-- Prove2me | Theorems.hex_56.hex_a9.Thm_ColomboGeneralK2_Odd_OneFanWindow_right_diagonalSupported_iff
-- name    : ColomboGeneralK2.Odd.OneFanWindow.right_diagonalSupported_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:43:55.024666+00:00
-- url     : https://prove2.me/theorems/56a94f9f-dca9-5874-b224-42abafa71c98
-- title:
--   One Fan Window: right diagonal Supported iff
-- statement:
--   Exact support criterion for a nonempty right-only solid window.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOneFanMinors.lean#L205-L255
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOneFanMinors.lean#L205-L255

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

theorem ColomboGeneralK2.Odd.OneFanWindow.right_diagonalSupported_iff (W : OneFanWindow D)
    (hside : W.side = .right) (hq : 0 < W.q) :
    DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D) W.rows W.cols ↔
      m + (D.beta (W.lastLabel hq) : Nat) - W.q ≤ W.rho := by sorry
