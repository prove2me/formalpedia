-- Prove2me | Theorems.hex_4f.hex_d0.Thm_ColomboGeneralK2_Odd_isTotallyNonnegative_transpose_iff
-- name    : ColomboGeneralK2.Odd.isTotallyNonnegative_transpose_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:49:39.832807+00:00
-- url     : https://prove2.me/theorems/4fd0c54b-7d35-53ac-9d29-4bcda2359ffd
-- title:
--   Odd: is Totally Nonnegative transpose iff
-- statement:
--   Total nonnegativity is invariant under transpose.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircaseSupport.lean#L65-L74
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircaseSupport.lean#L65-L74

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd

theorem ColomboGeneralK2.Odd.isTotallyNonnegative_transpose_iff {r c : Nat}
    (A : Matrix (Fin r) (Fin c) ℝ) :
    IsTotallyNonnegative A.transpose ↔ IsTotallyNonnegative A := by sorry
