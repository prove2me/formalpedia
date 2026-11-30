-- Prove2me | Theorems.hex_60.hex_45.Thm_NRR_BarredPermutation_isFacet_relabel
-- name    : NRR.BarredPermutation.isFacet_relabel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:13:39.950126+00:00
-- url     : https://prove2.me/theorems/60452809-2c81-51f0-beee-4051265059d1
-- title:
--   Barred Permutation: is Facet relabel
-- statement:
--   The Barred Permutation construction uses the is Facet relabel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/BarredPermutation.lean#L192-L196
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/BarredPermutation.lean#L192-L196

import Mathlib
import Definitions.hex_90.hex_44.Def_NRR_PrimeModel_PrimeSymmetry
import Definitions.hex_c1.hex_9b.Def_NRR_PrimePolyhedron_FoxNeuwirth_BarredPermutation
set_option autoImplicit true
open NRR
open scoped BigOperators
variable {p : ℕ}
open NRR.BarredPermutation

theorem NRR.BarredPermutation.isFacet_relabel
    {a b : BarredPermutation p}
    (h : a.IsFacet b) (σ : Equiv.Perm (Fin p)) :
    (a.relabel σ).IsFacet (b.relabel σ) := by sorry
