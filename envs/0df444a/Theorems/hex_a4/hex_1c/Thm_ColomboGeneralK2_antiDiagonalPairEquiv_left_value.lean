-- Prove2me | Theorems.hex_a4.hex_1c.Thm_ColomboGeneralK2_antiDiagonalPairEquiv_left_value
-- name    : ColomboGeneralK2.antiDiagonalPairEquiv_left_value
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:25:01.217278+00:00
-- url     : https://prove2.me/theorems/a41cb652-6715-5379-abd0-13e2733b3b06
-- title:
--   Colombo General K2: anti Diagonal Pair Equiv left value
-- statement:
--   The Colombo General K2 construction uses the anti Diagonal Pair Equiv left value property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/ComplementaryMinor.lean#L345-L347
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/ComplementaryMinor.lean#L345-L347

import Definitions.hex_d8.hex_42.Def_ColomboGeneralK2_MatrixAdapter
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Definitions.hex_60.hex_45.Def_ColomboGeneralK2_ComplementaryMinor
set_option autoImplicit true
open ColomboGeneralK2

theorem ColomboGeneralK2.antiDiagonalPairEquiv_left_value {s : Nat} (q : Fin s) :
    ((antiDiagonalPairEquiv s (q, 0) : Fin (2 * s)) : Nat) = q := by sorry
