-- Prove2me | Theorems.hex_c0.hex_ea.Thm_ColomboGeneralK2_Odd_knotAt_shiftVec
-- name    : ColomboGeneralK2.Odd.knotAt_shiftVec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:55:02.021322+00:00
-- url     : https://prove2.me/theorems/c0eafc07-3323-4ed4-b417-8af65092416d
-- title:
--   Odd: knot At shift Vec
-- statement:
--   The clamped extension of the shifted finite vector is the shifted clamped
--   extension.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddFiniteBSpline.lean#L64-L75
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddFiniteBSpline.lean#L64-L75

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

theorem ColomboGeneralK2.Odd.knotAt_shiftVec {n : Nat} [NeZero n] (K : Fin (n + 1) → ℝ) (j : Nat) :
    knotAt (shiftVec K) j = knotAt K (j + 1) := by sorry
