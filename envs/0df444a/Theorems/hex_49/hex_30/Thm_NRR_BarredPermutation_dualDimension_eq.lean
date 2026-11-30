-- Prove2me | Theorems.hex_49.hex_30.Thm_NRR_BarredPermutation_dualDimension_eq
-- name    : NRR.BarredPermutation.dualDimension_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:09:43.37385+00:00
-- url     : https://prove2.me/theorems/49303af1-9adf-51c2-b2b2-6d2714ef95a0
-- title:
--   Barred Permutation: dual Dimension eq
-- statement:
--   The Barred Permutation construction uses the dual Dimension eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/BarredPermutation.lean#L210-L214
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/BarredPermutation.lean#L210-L214

import Mathlib
import Definitions.hex_90.hex_44.Def_NRR_PrimeModel_PrimeSymmetry
import Definitions.hex_c1.hex_9b.Def_NRR_PrimePolyhedron_FoxNeuwirth_BarredPermutation
set_option autoImplicit true
open NRR
open scoped BigOperators
variable {p : ℕ}
open NRR.BarredPermutation

theorem NRR.BarredPermutation.dualDimension_eq
    (c : BarredPermutation p) (hp0 : 0 < p) :
    c.dualDimension = (p - 1) - c.bars.card := by sorry
