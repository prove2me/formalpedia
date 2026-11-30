-- Prove2me | Theorems.hex_64.hex_42.Thm_ColomboGeneralK2_Odd_paper_marsden_right
-- name    : ColomboGeneralK2.Odd.paper_marsden_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:16:49.417931+00:00
-- url     : https://prove2.me/theorems/6442d772-19f1-4413-afe3-6194147dc4fe
-- title:
--   Odd: paper marsden right
-- statement:
--   One-sided truncated-power reproduction for a right knot, with the exact
--   right-support truncation of the paper coefficient matrix.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddFiniteBSpline.lean#L970-L1121
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddFiniteBSpline.lean#L970-L1121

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

theorem ColomboGeneralK2.Odd.paper_marsden_right {m : Nat} (D : TwoFanData m) (hm : 3 ≤ m) (j : Fin m) (y : ℝ)
    (hy : D.leftAnchor < y ∧ y < D.rightAnchor) :
    truncPow (m - 2) (y - D.u j) =
      ∑ i : Fin (3 * m - 1),
        (if m - 1 + (D.beta j : Nat) ≤ (i : Nat) then
          ∏ h : Fin (m - 2), (D.openKnot (D.slideIndex i h) - D.u j)
        else 0) * paperBSpline D i y := by sorry
