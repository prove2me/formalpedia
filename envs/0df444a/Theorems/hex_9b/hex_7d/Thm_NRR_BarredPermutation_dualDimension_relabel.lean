-- Prove2me | Theorems.hex_9b.hex_7d.Thm_NRR_BarredPermutation_dualDimension_relabel
-- name    : NRR.BarredPermutation.dualDimension_relabel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:09:10.506881+00:00
-- url     : https://prove2.me/theorems/9b7d1136-2a31-59d4-9b31-bf6ef2ccba00
-- title:
--   Barred Permutation: dual Dimension relabel
-- statement:
--   The Barred Permutation construction uses the dual Dimension relabel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/BarredPermutation.lean#L122-L125
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/BarredPermutation.lean#L122-L125

import Mathlib
import Definitions.hex_90.hex_44.Def_NRR_PrimeModel_PrimeSymmetry
import Definitions.hex_c1.hex_9b.Def_NRR_PrimePolyhedron_FoxNeuwirth_BarredPermutation
set_option autoImplicit true
open NRR
open scoped BigOperators
variable {p : ℕ}
open NRR.BarredPermutation

theorem NRR.BarredPermutation.dualDimension_relabel
    (σ : Equiv.Perm (Fin p)) (c : BarredPermutation p) :
    (c.relabel σ).dualDimension = c.dualDimension := by sorry
