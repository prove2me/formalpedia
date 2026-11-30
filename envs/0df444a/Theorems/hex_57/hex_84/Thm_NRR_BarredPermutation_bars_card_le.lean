-- Prove2me | Theorems.hex_57.hex_84.Thm_NRR_BarredPermutation_bars_card_le
-- name    : NRR.BarredPermutation.bars_card_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:09:58.67204+00:00
-- url     : https://prove2.me/theorems/5784ac43-9ca5-5364-a0f3-0ff9ac909aa4
-- title:
--   Barred Permutation: bars card le
-- statement:
--   The Barred Permutation construction uses the bars card le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/BarredPermutation.lean#L198-L203
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/BarredPermutation.lean#L198-L203

import Mathlib
import Definitions.hex_90.hex_44.Def_NRR_PrimeModel_PrimeSymmetry
import Definitions.hex_c1.hex_9b.Def_NRR_PrimePolyhedron_FoxNeuwirth_BarredPermutation
set_option autoImplicit true
open NRR
open scoped BigOperators
variable {p : ℕ}
open NRR.BarredPermutation

theorem NRR.BarredPermutation.bars_card_le (c : BarredPermutation p) :
    c.bars.card ≤ p - 1 := by sorry
