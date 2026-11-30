-- Prove2me | Theorems.hex_d2.hex_eb.Thm_NRR_FoxNeuwirth_unsignedIncidence_of_not_facet
-- name    : NRR.FoxNeuwirth.unsignedIncidence_of_not_facet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:10:31.323748+00:00
-- url     : https://prove2.me/theorems/d2eb7b4a-49af-5bae-a5e6-3f35548d4c21
-- title:
--   Fox Neuwirth: unsigned Incidence of not facet
-- statement:
--   The Fox Neuwirth construction uses the unsigned Incidence of not facet property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrientedBoundary.lean#L52-L55
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrientedBoundary.lean#L52-L55

import Definitions.hex_1a.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_Orientation
import Definitions.hex_95.hex_b1.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrientedBoundary
set_option autoImplicit true
open NRR
variable {p : Nat}
open NRR.FoxNeuwirth
noncomputable section

theorem NRR.FoxNeuwirth.unsignedIncidence_of_not_facet
    {a b : BarredPermutation p} (h : ¬ a.IsFacet b) :
    unsignedIncidence a b = 0 := by sorry
