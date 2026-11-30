-- Prove2me | Theorems.hex_c8.hex_94.Thm_NRR_BarredPermutation_blockIndex_relabel
-- name    : NRR.BarredPermutation.blockIndex_relabel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:09:08.129456+00:00
-- url     : https://prove2.me/theorems/c8946161-d936-5110-99ea-868fe992b1d9
-- title:
--   Barred Permutation: block Index relabel
-- statement:
--   The Barred Permutation construction uses the block Index relabel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/BarredPermutation.lean#L106-L109
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/BarredPermutation.lean#L106-L109

import Mathlib
import Definitions.hex_90.hex_44.Def_NRR_PrimeModel_PrimeSymmetry
import Definitions.hex_c1.hex_9b.Def_NRR_PrimePolyhedron_FoxNeuwirth_BarredPermutation
set_option autoImplicit true
open NRR
open scoped BigOperators
variable {p : ℕ}
open NRR.BarredPermutation

theorem NRR.BarredPermutation.blockIndex_relabel
    (σ : Equiv.Perm (Fin p)) (c : BarredPermutation p) (i : Fin p) :
    (c.relabel σ).blockIndex i = c.blockIndex (σ.symm i) := by sorry

attribute [defeq] NRR.BarredPermutation.blockIndex_relabel
