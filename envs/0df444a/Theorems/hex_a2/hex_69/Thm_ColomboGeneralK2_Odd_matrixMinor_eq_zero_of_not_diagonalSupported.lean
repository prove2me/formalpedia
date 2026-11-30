-- Prove2me | Theorems.hex_a2.hex_69.Thm_ColomboGeneralK2_Odd_matrixMinor_eq_zero_of_not_diagonalSupported
-- name    : ColomboGeneralK2.Odd.matrixMinor_eq_zero_of_not_diagonalSupported
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:36:55.894968+00:00
-- url     : https://prove2.me/theorems/a26994cc-238d-5869-ab23-2c23a23acc04
-- title:
--   Odd: matrix Minor eq zero of not diagonal Supported
-- statement:
--   Hall's obstruction for a monotone interval support: if even one entry of
--   the sorted diagonal is outside its column interval, the whole minor vanishes.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircaseSupport.lean#L336-L347
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircaseSupport.lean#L336-L347

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd

theorem ColomboGeneralK2.Odd.matrixMinor_eq_zero_of_not_diagonalSupported
    {r c k : Nat} {M : Matrix (Fin r) (Fin c) ℝ}
    (S : MonotoneColumnIntervalSupport M)
    (rows : Fin k ↪o Fin r) (cols : Fin k ↪o Fin c)
    (h : ¬ DiagonalSupported S rows cols) :
    matrixMinor M rows cols = 0 := by sorry
