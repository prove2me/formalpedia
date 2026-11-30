-- Prove2me | Theorems.hex_b8.hex_91.Thm_ColomboGeneralK2_Odd_isTotallyNonnegative_submatrix
-- name    : ColomboGeneralK2.Odd.isTotallyNonnegative_submatrix
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:51:06.565214+00:00
-- url     : https://prove2.me/theorems/b8917b8e-b2fc-4f6e-ac82-f4af30d24746
-- title:
--   Odd: is Totally Nonnegative submatrix
-- statement:
--   Submatrix by increasing embeddings preserves total nonnegativity.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineCollocation.lean#L123-L129
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineCollocation.lean#L123-L129

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_be.hex_0d.Def_ColomboGeneralK2_OddBSplineRefinement
import Definitions.hex_c0.hex_b7.Def_ColomboGeneralK2_OddFiniteBSpline
import Definitions.hex_39.hex_df.Def_ColomboGeneralK2_OddCriticalSplitBridge
import Definitions.hex_f0.hex_4d.Def_ColomboGeneralK2_OddTwoFanData
import Definitions.hex_65.hex_7f.Def_ColomboGeneralK2_OddBSplineCollocation
set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section

theorem ColomboGeneralK2.Odd.isTotallyNonnegative_submatrix {r c r' c' : Nat} (A : Matrix (Fin r) (Fin c) ℝ)
    (f : Fin r' ↪o Fin r) (g : Fin c' ↪o Fin c) (hA : IsTotallyNonnegative A) :
    IsTotallyNonnegative (A.submatrix f g) := by sorry
