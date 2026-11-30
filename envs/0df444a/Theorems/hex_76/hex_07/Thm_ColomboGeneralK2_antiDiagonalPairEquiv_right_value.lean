-- Prove2me | Theorems.hex_76.hex_07.Thm_ColomboGeneralK2_antiDiagonalPairEquiv_right_value
-- name    : ColomboGeneralK2.antiDiagonalPairEquiv_right_value
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:25:12.932108+00:00
-- url     : https://prove2.me/theorems/7607a0c2-5090-4aba-935c-87af5842164a
-- title:
--   Colombo General K2: anti Diagonal Pair Equiv right value
-- statement:
--   The Colombo General K2 construction uses the anti Diagonal Pair Equiv right value property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/ComplementaryMinor.lean#L349-L352
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/ComplementaryMinor.lean#L349-L352

import Definitions.hex_d8.hex_42.Def_ColomboGeneralK2_MatrixAdapter
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Definitions.hex_60.hex_45.Def_ColomboGeneralK2_ComplementaryMinor
set_option autoImplicit true
open ColomboGeneralK2

theorem ColomboGeneralK2.antiDiagonalPairEquiv_right_value {s : Nat} (q : Fin s) :
    ((antiDiagonalPairEquiv s (q, 1) : Fin (2 * s)) : Nat) =
      2 * s - 1 - q := by sorry
