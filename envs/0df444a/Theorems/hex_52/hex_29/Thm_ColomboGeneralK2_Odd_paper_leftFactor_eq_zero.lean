-- Prove2me | Theorems.hex_52.hex_29.Thm_ColomboGeneralK2_Odd_paper_leftFactor_eq_zero
-- name    : ColomboGeneralK2.Odd.paper_leftFactor_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:56:20.258352+00:00
-- url     : https://prove2.me/theorems/5229fa72-3f17-457b-8957-99682303071a
-- title:
--   Odd: paper left Factor eq zero
-- statement:
--   Left Marsden factors vanish for rows strictly above the left support but
--   not past the root knot.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddFiniteBSpline.lean#L807-L832
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddFiniteBSpline.lean#L807-L832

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

theorem ColomboGeneralK2.Odd.paper_leftFactor_eq_zero {m : Nat} (D : TwoFanData m) (hm : 3 ≤ m) (j : Fin m)
    {i : Fin (3 * m - 1)} (hi1 : (D.alpha j : Nat) < (i : Nat))
    (hi2 : (i : Nat) ≤ (D.alpha j : Nat) + (m - 2)) :
    (∏ h : Fin (m - 2), (D.s j - D.openKnot (D.slideIndex i h))) = 0 := by sorry
