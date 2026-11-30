-- Prove2me | Theorems.hex_b7.hex_a3.Thm_NRR_BarredPermutation_blockCount_relabel
-- name    : NRR.BarredPermutation.blockCount_relabel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:09:09.048462+00:00
-- url     : https://prove2.me/theorems/b7a3df6e-7bcd-5a54-a2dc-878232796261
-- title:
--   Barred Permutation: block Count relabel
-- statement:
--   The Barred Permutation construction uses the block Count relabel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/BarredPermutation.lean#L117-L120
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/BarredPermutation.lean#L117-L120

import Mathlib
import Definitions.hex_90.hex_44.Def_NRR_PrimeModel_PrimeSymmetry
import Definitions.hex_c1.hex_9b.Def_NRR_PrimePolyhedron_FoxNeuwirth_BarredPermutation
set_option autoImplicit true
open NRR
open scoped BigOperators
variable {p : ℕ}
open NRR.BarredPermutation

theorem NRR.BarredPermutation.blockCount_relabel
    (σ : Equiv.Perm (Fin p)) (c : BarredPermutation p) :
    (c.relabel σ).blockCount = c.blockCount := by sorry
