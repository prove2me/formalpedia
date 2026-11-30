-- Prove2me | Theorems.hex_d8.hex_8c.Thm_NRR_BarredPermutation_dualDimension_top
-- name    : NRR.BarredPermutation.dualDimension_top
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:13:41.510756+00:00
-- url     : https://prove2.me/theorems/d88c551e-9d53-54a2-b866-fcad194076dd
-- title:
--   Barred Permutation: dual Dimension top
-- statement:
--   The Barred Permutation construction uses the dual Dimension top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/BarredPermutation.lean#L216-L222
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/BarredPermutation.lean#L216-L222

import Mathlib
import Definitions.hex_90.hex_44.Def_NRR_PrimeModel_PrimeSymmetry
import Definitions.hex_c1.hex_9b.Def_NRR_PrimePolyhedron_FoxNeuwirth_BarredPermutation
set_option autoImplicit true
open NRR
open scoped BigOperators
variable {p : ℕ}
open NRR.BarredPermutation

theorem NRR.BarredPermutation.dualDimension_top
    (c : BarredPermutation p) (hp0 : 0 < p)
    (hc : c.IsTop) :
    c.dualDimension = p - 1 := by sorry
