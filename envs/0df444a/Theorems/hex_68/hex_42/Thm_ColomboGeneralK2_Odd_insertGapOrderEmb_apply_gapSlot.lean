-- Prove2me | Theorems.hex_68.hex_42.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_gapSlot
-- name    : ColomboGeneralK2.Odd.insertGapOrderEmb_apply_gapSlot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:16:25.550162+00:00
-- url     : https://prove2.me/theorems/6842ac58-9819-54c0-8f26-30e6cb28c94a
-- title:
--   Odd: insert Gap Order Emb apply gap Slot
-- statement:
--   The Odd construction uses the insert Gap Order Emb apply gap Slot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircaseSupport.lean#L249-L253
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircaseSupport.lean#L249-L253

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd

theorem ColomboGeneralK2.Odd.insertGapOrderEmb_apply_gapSlot {k n : Nat}
    (e : Fin (k + 1) ↪o Fin n) (i : Fin k)
    (hgap : (e i.castSucc : Nat) + 1 < (e i.succ : Nat)) :
    insertGapOrderEmb e i hgap (gapSlot i) = gapValue e i hgap := by sorry
