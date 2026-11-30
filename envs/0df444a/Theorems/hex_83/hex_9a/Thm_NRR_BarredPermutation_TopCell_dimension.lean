-- Prove2me | Theorems.hex_83.hex_9a.Thm_NRR_BarredPermutation_TopCell_dimension
-- name    : NRR.BarredPermutation.TopCell.dimension
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:17:26.88294+00:00
-- url     : https://prove2.me/theorems/839af924-5ef0-5b5f-96cc-0968f242e0d9
-- title:
--   Top Cell: dimension
-- statement:
--   The Top Cell construction uses the dimension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/TopCells.lean#L86-L89
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/TopCells.lean#L86-L89

import Definitions.hex_4d.hex_3b.Def_NRR_PrimePolyhedron_FoxNeuwirth_Strata
import Definitions.hex_1c.hex_c5.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopCells
set_option autoImplicit true
open NRR
variable {p : ℕ}
open NRR.BarredPermutation
open NRR.BarredPermutation.TopCell

theorem NRR.BarredPermutation.TopCell.dimension
    (hp : Nat.Prime p) (c : TopCell p) :
    c.1.dualDimension = p - 1 := by sorry
