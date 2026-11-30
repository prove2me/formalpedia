-- Prove2me | Theorems.hex_62.hex_4d.Thm_ColomboGeneralK2_Odd_matrixMinor_submatrix
-- name    : ColomboGeneralK2.Odd.matrixMinor_submatrix
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:25:13.959021+00:00
-- url     : https://prove2.me/theorems/624dd9db-5e26-5046-a722-3fb32e5b0f8e
-- title:
--   Odd: matrix Minor submatrix
-- statement:
--   Selecting a minor after taking a submatrix composes the two increasing
--   row and column embeddings.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircaseSupport.lean#L42-L48
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircaseSupport.lean#L42-L48

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd

theorem ColomboGeneralK2.Odd.matrixMinor_submatrix {r c k l : Nat}
    (A : Matrix (Fin r) (Fin c) ℝ)
    (rows : Fin k ↪o Fin r) (cols : Fin k ↪o Fin c)
    (subRows subCols : Fin l ↪o Fin k) :
    matrixMinor (A.submatrix rows cols) subRows subCols =
      matrixMinor A (subRows.comp rows) (subCols.comp cols) := by sorry
