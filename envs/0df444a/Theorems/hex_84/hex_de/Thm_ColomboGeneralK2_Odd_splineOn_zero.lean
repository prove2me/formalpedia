-- Prove2me | Theorems.hex_84.hex_de.Thm_ColomboGeneralK2_Odd_splineOn_zero
-- name    : ColomboGeneralK2.Odd.splineOn_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:42:47.266068+00:00
-- url     : https://prove2.me/theorems/84de31ef-a8df-54d1-9108-cbea8764478c
-- title:
--   Odd: spline On zero
-- statement:
--   The Odd construction uses the spline On zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddFiniteBSpline.lean#L101-L103
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddFiniteBSpline.lean#L101-L103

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

theorem ColomboGeneralK2.Odd.splineOn_zero {n : Nat} [NeZero n] (K : Fin n → ℝ) (i : Nat) (y : ℝ) :
    splineOn K i 0 y = if knotAt K i ≤ y ∧ y < knotAt K (i + 1) then 1 else 0 := by sorry
