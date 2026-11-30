-- Prove2me | Theorems.hex_a0.hex_2e.Thm_ColomboGeneralK2_Odd_FanMinorWindow_openKnot_lt_openKnot_of_lt
-- name    : ColomboGeneralK2.Odd.FanMinorWindow.openKnot_lt_openKnot_of_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:52:19.172588+00:00
-- url     : https://prove2.me/theorems/a02ee2ca-dc19-5d67-b5a4-9fb688200938
-- title:
--   Fan Minor Window: open Knot lt open Knot of lt
-- statement:
--   The open vector is strictly increasing between an entry before the
--   right anchor and a later entry after the repeated left-anchor block.  These
--   are exactly the positions occupied by the early and late seam roots.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanSmallSeam.lean#L510-L534
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanSmallSeam.lean#L510-L534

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

theorem ColomboGeneralK2.Odd.FanMinorWindow.openKnot_lt_openKnot_of_lt (D : TwoFanData m)
    (a b : Fin (4 * m - 2)) (hab : a < b)
    (ha : (a : Nat) < 3 * m - 1) (hb : m - 1 ≤ (b : Nat)) :
    D.openKnot a < D.openKnot b := by sorry
