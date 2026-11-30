-- Prove2me | Theorems.hex_d1.hex_c5.Thm_ColomboGeneralK2_naturalFinsetShuffle_selectedColumn_left
-- name    : ColomboGeneralK2.naturalFinsetShuffle_selectedColumn_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:23:11.134941+00:00
-- url     : https://prove2.me/theorems/d1c58665-ccc2-53ca-9cec-345821838d39
-- title:
--   Colombo General K2: natural Finset Shuffle selected Column left
-- statement:
--   On the selected branch, the natural shuffle gives exactly the production
--   sorted selected-pair column, including side order `0,1`.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/ComplementaryMinor.lean#L587-L596
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/ComplementaryMinor.lean#L587-L596

import Definitions.hex_d8.hex_42.Def_ColomboGeneralK2_MatrixAdapter
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Definitions.hex_60.hex_45.Def_ColomboGeneralK2_ComplementaryMinor
set_option autoImplicit true
open ColomboGeneralK2

theorem ColomboGeneralK2.naturalFinsetShuffle_selectedColumn_left {m : Nat}
    (S : Finset (Fin (m + 2))) (hs : S.card = m) (hc : Sᶜ.card = 2)
    (col : Fin (2 * m)) :
    (antiDiagonalPairEquiv (m + 2)).symm
        (naturalPowerEquiv m (naturalFinsetShuffle S hs hc (Sum.inl col))) =
      selectedPairColumn (sortedPairVectorOfCard S hs) col := by sorry
