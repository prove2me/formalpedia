-- Prove2me | Theorems.hex_89.hex_25.Thm_NRR_BarredPermutation_blockCount_eq
-- name    : NRR.BarredPermutation.blockCount_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:13:40.896361+00:00
-- url     : https://prove2.me/theorems/8925e13d-c100-597d-976c-81d81cf9b4a7
-- title:
--   Barred Permutation: block Count eq
-- statement:
--   The Barred Permutation construction uses the block Count eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/BarredPermutation.lean#L205-L208
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/BarredPermutation.lean#L205-L208

import Mathlib
import Definitions.hex_90.hex_44.Def_NRR_PrimeModel_PrimeSymmetry
import Definitions.hex_c1.hex_9b.Def_NRR_PrimePolyhedron_FoxNeuwirth_BarredPermutation
set_option autoImplicit true
open NRR
open scoped BigOperators
variable {p : ℕ}
open NRR.BarredPermutation

theorem NRR.BarredPermutation.blockCount_eq
    (c : BarredPermutation p) (hp0 : 0 < p) :
    c.blockCount = c.bars.card + 1 := by sorry
