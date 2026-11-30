-- Prove2me | Theorems.hex_a0.hex_dd.Thm_NRR_FoxNeuwirth_mem_facets_iff
-- name    : NRR.FoxNeuwirth.mem_facets_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:10:26.726081+00:00
-- url     : https://prove2.me/theorems/a0dd7a67-0a1c-5ea7-b0a1-b5de8dff7643
-- title:
--   Fox Neuwirth: mem facets iff
-- statement:
--   The Fox Neuwirth construction uses the mem facets iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrientedBoundary.lean#L35-L37
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrientedBoundary.lean#L35-L37

import Definitions.hex_1a.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_Orientation
import Definitions.hex_95.hex_b1.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrientedBoundary
set_option autoImplicit true
open NRR
variable {p : Nat}
open NRR.FoxNeuwirth
noncomputable section

theorem NRR.FoxNeuwirth.mem_facets_iff (a b : BarredPermutation p) :
    a ∈ facets b ↔ a.IsFacet b := by sorry
