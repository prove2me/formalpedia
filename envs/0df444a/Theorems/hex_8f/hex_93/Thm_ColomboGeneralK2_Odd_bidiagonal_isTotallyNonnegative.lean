-- Prove2me | Theorems.hex_8f.hex_93.Thm_ColomboGeneralK2_Odd_bidiagonal_isTotallyNonnegative
-- name    : ColomboGeneralK2.Odd.bidiagonal_isTotallyNonnegative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:57:10.422601+00:00
-- url     : https://prove2.me/theorems/8f9374cd-6371-555e-a88f-e71180e24dc3
-- title:
--   Odd: bidiagonal is Totally Nonnegative
-- statement:
--   An upper bidiagonal matrix with nonnegative entries is totally nonnegative.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineRefinement.lean#L958-L1008
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineRefinement.lean#L958-L1008

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_c0.hex_b7.Def_ColomboGeneralK2_OddFiniteBSpline
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_be.hex_0d.Def_ColomboGeneralK2_OddBSplineRefinement
set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section

theorem ColomboGeneralK2.Odd.bidiagonal_isTotallyNonnegative {r c : Nat} (A : Matrix (Fin r) (Fin c) ℝ)
    (hbidiag : ∀ i j, A i j ≠ 0 → (j : Nat) = (i : Nat) ∨ (j : Nat) = (i : Nat) + 1)
    (hnonneg : ∀ i j, 0 ≤ A i j) : IsTotallyNonnegative A := by sorry
