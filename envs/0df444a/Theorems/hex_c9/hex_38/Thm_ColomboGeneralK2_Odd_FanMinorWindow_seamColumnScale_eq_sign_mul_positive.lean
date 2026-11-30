-- Prove2me | Theorems.hex_c9.hex_38.Thm_ColomboGeneralK2_Odd_FanMinorWindow_seamColumnScale_eq_sign_mul_positive
-- name    : ColomboGeneralK2.Odd.FanMinorWindow.seamColumnScale_eq_sign_mul_positive
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:52:40.887362+00:00
-- url     : https://prove2.me/theorems/c93869f7-9444-5a77-ae45-eb038b7818a2
-- title:
--   Fan Minor Window: seam Column Scale eq sign mul positive
-- statement:
--   The Fan Minor Window construction uses the seam Column Scale eq sign mul positive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanSmallSeam.lean#L673-L697
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanSmallSeam.lean#L673-L697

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

theorem ColomboGeneralK2.Odd.FanMinorWindow.seamColumnScale_eq_sign_mul_positive (W : FanMinorWindow D)
    (hq0 : 0 < W.q) (hq : W.q ≤ m - 1) (t : Fin W.q) :
    W.seamColumnScale hq0 t =
      (if (t : Nat) < W.b then (-1 : ℝ) ^ (W.q - 1) else 1) *
        W.seamPositiveScale hq0 t := by sorry
