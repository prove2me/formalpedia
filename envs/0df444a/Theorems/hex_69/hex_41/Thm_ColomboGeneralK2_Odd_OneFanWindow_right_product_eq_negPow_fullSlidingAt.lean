-- Prove2me | Theorems.hex_69.hex_41.Thm_ColomboGeneralK2_Odd_OneFanWindow_right_product_eq_negPow_fullSlidingAt
-- name    : ColomboGeneralK2.Odd.OneFanWindow.right_product_eq_negPow_fullSlidingAt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:53:07.784076+00:00
-- url     : https://prove2.me/theorems/69416df4-e701-5bc2-9c72-9dfc8210996f
-- title:
--   One Fan Window: right product eq neg Pow full Sliding At
-- statement:
--   Reversing every factor of a full sliding product gives the uniform
--   right-column sign.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOneFanMinors.lean#L336-L346
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOneFanMinors.lean#L336-L346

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

theorem ColomboGeneralK2.Odd.OneFanWindow.right_product_eq_negPow_fullSlidingAt (D : TwoFanData m)
    (i : Fin (3 * m - 1)) (y : ℝ) :
    Finset.univ.prod (fun h : Fin (m - 2) ↦
      D.openKnot (D.slideIndex i h) - y) =
      (-1 : ℝ) ^ (m - 2) * fullSlidingAt D i y := by sorry
