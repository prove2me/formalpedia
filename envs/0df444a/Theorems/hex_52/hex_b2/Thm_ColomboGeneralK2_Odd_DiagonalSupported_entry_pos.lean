-- Prove2me | Theorems.hex_52.hex_b2.Thm_ColomboGeneralK2_Odd_DiagonalSupported_entry_pos
-- name    : ColomboGeneralK2.Odd.DiagonalSupported.entry_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:29:09.414941+00:00
-- url     : https://prove2.me/theorems/52b2838c-d3e5-4756-a383-26450263fd62
-- title:
--   Diagonal Supported: entry pos
-- statement:
--   Every entry on a supported increasing diagonal is strictly positive.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircaseSupport.lean#L104-L109
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircaseSupport.lean#L104-L109

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd

theorem ColomboGeneralK2.Odd.DiagonalSupported.entry_pos {r c k : Nat}
    {A : Matrix (Fin r) (Fin c) ℝ} {S : MonotoneColumnIntervalSupport A}
    {rows : Fin k ↪o Fin r} {cols : Fin k ↪o Fin c}
    (h : DiagonalSupported S rows cols) (t : Fin k) :
    0 < A (rows t) (cols t) := by sorry
