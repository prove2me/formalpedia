-- Prove2me | Theorems.hex_cd.hex_4f.Thm_NRR_BarredPermutation_isFace_trans
-- name    : NRR.BarredPermutation.isFace_trans
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:13:39.042243+00:00
-- url     : https://prove2.me/theorems/cd4fceae-e050-533a-b145-559a4a0bec63
-- title:
--   Barred Permutation: is Face trans
-- statement:
--   The Barred Permutation construction uses the is Face trans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/BarredPermutation.lean#L158-L170
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/BarredPermutation.lean#L158-L170

import Mathlib
import Definitions.hex_90.hex_44.Def_NRR_PrimeModel_PrimeSymmetry
import Definitions.hex_c1.hex_9b.Def_NRR_PrimePolyhedron_FoxNeuwirth_BarredPermutation
set_option autoImplicit true
open NRR
open scoped BigOperators
variable {p : ℕ}
open NRR.BarredPermutation

theorem NRR.BarredPermutation.isFace_trans
    {a b c : BarredPermutation p}
    (hab : a.IsFace b) (hbc : b.IsFace c) :
    a.IsFace c := by sorry
