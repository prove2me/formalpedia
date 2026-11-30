-- Prove2me | Theorems.hex_50.hex_c5.Thm_ColomboGeneralK2_Odd_OneFanWindow_leftFullCofactor_diagonalSupported
-- name    : ColomboGeneralK2.Odd.OneFanWindow.leftFullCofactor_diagonalSupported
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:53:54.102174+00:00
-- url     : https://prove2.me/theorems/50c53b79-abfe-450d-95cf-83c5e954c3eb
-- title:
--   One Fan Window: left Full Cofactor diagonal Supported
-- statement:
--   The left cofactor window is diagonally supported.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOneFanMinors.lean#L863-L878
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOneFanMinors.lean#L863-L878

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

theorem ColomboGeneralK2.Odd.OneFanWindow.leftFullCofactor_diagonalSupported (D : TwoFanData m) :
    DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D)
      (leftFullCofactorWindow D).rows (leftFullCofactorWindow D).cols := by sorry
