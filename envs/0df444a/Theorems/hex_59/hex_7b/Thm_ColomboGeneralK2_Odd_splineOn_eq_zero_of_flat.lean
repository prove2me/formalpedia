-- Prove2me | Theorems.hex_59.hex_7b.Thm_ColomboGeneralK2_Odd_splineOn_eq_zero_of_flat
-- name    : ColomboGeneralK2.Odd.splineOn_eq_zero_of_flat
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:45:55.74113+00:00
-- url     : https://prove2.me/theorems/597b00b5-5f57-57e7-9731-ffe11f4ce83d
-- title:
--   Odd: spline On eq zero of flat
-- statement:
--   A flat window produces the identically zero spline.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddFiniteBSpline.lean#L132-L165
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddFiniteBSpline.lean#L132-L165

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

theorem ColomboGeneralK2.Odd.splineOn_eq_zero_of_flat {n : Nat} [NeZero n] {K : Fin n → ℝ} (hK : Monotone K)
    (i k : Nat) (y : ℝ) (h : knotAt K i = knotAt K (i + k + 1)) :
    splineOn K i k y = 0 := by sorry
