-- Prove2me | Theorems.hex_a2.hex_26.Thm_ColomboGeneralK2_naturalReindexedY_selected_right
-- name    : ColomboGeneralK2.naturalReindexedY_selected_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:23:18.658769+00:00
-- url     : https://prove2.me/theorems/a22651ca-fb7f-54d4-94e7-bb9329a2796c
-- title:
--   Colombo General K2: natural Reindexed Y selected right
-- statement:
--   Selecting the right branch recovers the literal production matrix for the
--   sorted complementary pair set.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/ComplementaryMinor.lean#L628-L639
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/ComplementaryMinor.lean#L628-L639

import Definitions.hex_d8.hex_42.Def_ColomboGeneralK2_MatrixAdapter
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Definitions.hex_60.hex_45.Def_ColomboGeneralK2_ComplementaryMinor
set_option autoImplicit true
open ColomboGeneralK2

theorem ColomboGeneralK2.naturalReindexedY_selected_right
    {R : Type*} {m : Nat}
    (Y : Fin (m + 2) → Fin 4 → Fin 2 → R)
    (S : Finset (Fin (m + 2))) (hs : S.card = m) (hc : Sᶜ.card = 2) :
    (naturalReindexedY Y).submatrix id
        (naturalFinsetShuffle S hs hc ∘ Sum.inr) =
      selectedPairMatrix Y (sortedPairVectorOfCard Sᶜ hc) := by sorry
