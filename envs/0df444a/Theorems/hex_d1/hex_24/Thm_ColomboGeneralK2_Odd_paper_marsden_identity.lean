-- Prove2me | Theorems.hex_d1.hex_24.Thm_ColomboGeneralK2_Odd_paper_marsden_identity
-- name    : ColomboGeneralK2.Odd.paper_marsden_identity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:46:15.135+00:00
-- url     : https://prove2.me/theorems/d124740d-9714-5ed3-b0ce-eb81f6627ab0
-- title:
--   Odd: paper marsden identity
-- statement:
--   The full Marsden identity in the paper indexing, scalar one.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddFiniteBSpline.lean#L864-L904
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddFiniteBSpline.lean#L864-L904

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

theorem ColomboGeneralK2.Odd.paper_marsden_identity {m : Nat} (D : TwoFanData m) (hm : 3 ≤ m) (t y : ℝ)
    (hy : D.leftAnchor < y ∧ y < D.rightAnchor) :
    (t - y) ^ (m - 2) =
      ∑ i : Fin (3 * m - 1),
        (∏ h : Fin (m - 2), (t - D.openKnot (D.slideIndex i h))) * paperBSpline D i y := by sorry
