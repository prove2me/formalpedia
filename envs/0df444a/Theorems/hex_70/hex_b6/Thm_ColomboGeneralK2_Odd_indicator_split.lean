-- Prove2me | Theorems.hex_70.hex_b6.Thm_ColomboGeneralK2_Odd_indicator_split
-- name    : ColomboGeneralK2.Odd.indicator_split
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:45:58.148137+00:00
-- url     : https://prove2.me/theorems/70b65392-1b4d-5340-b1bb-e4b5c4b3ba0e
-- title:
--   Odd: indicator split
-- statement:
--   Splitting one half-open interval at an interior point.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddFiniteBSpline.lean#L234-L253
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddFiniteBSpline.lean#L234-L253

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

theorem ColomboGeneralK2.Odd.indicator_split {a b c y : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    (if a ≤ y ∧ y < b then (1 : ℝ) else 0) +
        (if b ≤ y ∧ y < c then 1 else 0) =
      if a ≤ y ∧ y < c then 1 else 0 := by sorry
