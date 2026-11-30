-- Prove2me | Theorems.hex_55.hex_65.Thm_ColomboGeneralK2_Odd_OneFanWindow_left_diagonalSupported_iff
-- name    : ColomboGeneralK2.Odd.OneFanWindow.left_diagonalSupported_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:44:02.881223+00:00
-- url     : https://prove2.me/theorems/55656f99-150a-49a0-8f26-48b89d92a64f
-- title:
--   One Fan Window: left diagonal Supported iff
-- statement:
--   Exact support criterion for a nonempty left-only solid window.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOneFanMinors.lean#L178-L202
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOneFanMinors.lean#L178-L202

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

theorem ColomboGeneralK2.Odd.OneFanWindow.left_diagonalSupported_iff (W : OneFanWindow D)
    (hside : W.side = .left) (hq : 0 < W.q) :
    DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D) W.rows W.cols ↔
      W.rho ≤ (D.alpha (W.firstLabel hq) : Nat) := by sorry
