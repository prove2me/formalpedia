-- Prove2me | Theorems.hex_b2.hex_8f.Thm_ColomboGeneralK2_Odd_OneFanWindow_minor_pos_of_q_eq_one
-- name    : ColomboGeneralK2.Odd.OneFanWindow.minor_pos_of_q_eq_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:33:27.770501+00:00
-- url     : https://prove2.me/theorems/b28ff769-4e1b-51ae-b3a2-28428ce1e293
-- title:
--   One Fan Window: minor pos of q eq one
-- statement:
--   A supported order-one one-fan minor is its positive diagonal entry.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOneFanMinors.lean#L424-L431
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOneFanMinors.lean#L424-L431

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

theorem ColomboGeneralK2.Odd.OneFanWindow.minor_pos_of_q_eq_one (W : OneFanWindow D) (hq : W.q = 1)
    (hsupp : DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D)
      W.rows W.cols) : 0 < W.minor := by sorry
