-- Prove2me | Theorems.hex_6c.hex_94.Thm_ColomboGeneralK2_naturalFinsetShuffle_selectedColumn_right
-- name    : ColomboGeneralK2.naturalFinsetShuffle_selectedColumn_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:23:32.404901+00:00
-- url     : https://prove2.me/theorems/6c94eb45-166b-4d76-9a63-18f9a4d526b0
-- title:
--   Colombo General K2: natural Finset Shuffle selected Column right
-- statement:
--   On the complementary branch, the same shuffle gives exactly the production
--   sorted complement-pair column, again in side order `0,1`.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/ComplementaryMinor.lean#L600-L609
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/ComplementaryMinor.lean#L600-L609

import Definitions.hex_d8.hex_42.Def_ColomboGeneralK2_MatrixAdapter
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Definitions.hex_60.hex_45.Def_ColomboGeneralK2_ComplementaryMinor
set_option autoImplicit true
open ColomboGeneralK2

theorem ColomboGeneralK2.naturalFinsetShuffle_selectedColumn_right {m : Nat}
    (S : Finset (Fin (m + 2))) (hs : S.card = m) (hc : Sᶜ.card = 2)
    (col : Fin 4) :
    (antiDiagonalPairEquiv (m + 2)).symm
        (naturalPowerEquiv m (naturalFinsetShuffle S hs hc (Sum.inr col))) =
      selectedPairColumn (sortedPairVectorOfCard Sᶜ hc) col := by sorry
