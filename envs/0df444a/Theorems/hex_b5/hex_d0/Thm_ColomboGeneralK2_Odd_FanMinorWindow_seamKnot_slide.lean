-- Prove2me | Theorems.hex_b5.hex_d0.Thm_ColomboGeneralK2_Odd_FanMinorWindow_seamKnot_slide
-- name    : ColomboGeneralK2.Odd.FanMinorWindow.seamKnot_slide
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:41:48.76421+00:00
-- url     : https://prove2.me/theorems/b5d09af6-ee8e-47cd-b390-7ed1ac7f5a6d
-- title:
--   Fan Minor Window: seam Knot slide
-- statement:
--   The Fan Minor Window construction uses the seam Knot slide property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanSmallSeam.lean#L92-L109
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanSmallSeam.lean#L92-L109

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

theorem ColomboGeneralK2.Odd.FanMinorWindow.seamKnot_slide (W : FanMinorWindow D) (v : Fin W.q)
    (h : Fin (m - 2)) :
    W.seamKnot ((v : Nat) + (h : Nat) + 1) =
      D.openKnot (D.slideIndex (W.fanRows v) h) := by sorry
