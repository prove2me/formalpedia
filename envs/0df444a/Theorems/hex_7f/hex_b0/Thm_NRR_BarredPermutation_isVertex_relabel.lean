-- Prove2me | Theorems.hex_7f.hex_b0.Thm_NRR_BarredPermutation_isVertex_relabel
-- name    : NRR.BarredPermutation.isVertex_relabel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:12:51.948771+00:00
-- url     : https://prove2.me/theorems/7fb06f52-065f-467d-bad0-806365315b59
-- title:
--   Barred Permutation: is Vertex relabel
-- statement:
--   The Barred Permutation construction uses the is Vertex relabel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/BarredPermutation.lean#L132-L135
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/BarredPermutation.lean#L132-L135

import Mathlib
import Definitions.hex_90.hex_44.Def_NRR_PrimeModel_PrimeSymmetry
import Definitions.hex_c1.hex_9b.Def_NRR_PrimePolyhedron_FoxNeuwirth_BarredPermutation
set_option autoImplicit true
open NRR
open scoped BigOperators
variable {p : ℕ}
open NRR.BarredPermutation

theorem NRR.BarredPermutation.isVertex_relabel
    (σ : Equiv.Perm (Fin p)) (c : BarredPermutation p) :
    (c.relabel σ).IsVertex ↔ c.IsVertex := by sorry
