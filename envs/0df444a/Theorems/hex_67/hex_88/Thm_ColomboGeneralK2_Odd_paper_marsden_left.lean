-- Prove2me | Theorems.hex_67.hex_88.Thm_ColomboGeneralK2_Odd_paper_marsden_left
-- name    : ColomboGeneralK2.Odd.paper_marsden_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:16:38.370378+00:00
-- url     : https://prove2.me/theorems/67886268-aa4c-5c76-85cc-003e094cd131
-- title:
--   Odd: paper marsden left
-- statement:
--   One-sided truncated-power reproduction for a left knot, with the exact
--   left-support truncation of the paper coefficient matrix.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddFiniteBSpline.lean#L908-L966
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddFiniteBSpline.lean#L908-L966

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Definitions.hex_a3.hex_58.Def_ColomboGeneralK2_OddDeBruijnSignatures
import Definitions.hex_c0.hex_b7.Def_ColomboGeneralK2_OddFiniteBSpline
set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section

theorem ColomboGeneralK2.Odd.paper_marsden_left {m : Nat} (D : TwoFanData m) (hm : 3 ≤ m) (j : Fin m) (y : ℝ)
    (hy : D.leftAnchor < y ∧ y < D.rightAnchor) :
    truncPow (m - 2) (D.s j - y) =
      ∑ i : Fin (3 * m - 1),
        (if (i : Nat) ≤ (D.alpha j : Nat) then
          ∏ h : Fin (m - 2), (D.s j - D.openKnot (D.slideIndex i h))
        else 0) * paperBSpline D i y := by sorry
