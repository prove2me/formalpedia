-- Prove2me | Theorems.hex_52.hex_c4.Thm_NRR_FoxNeuwirth_signedIncidence_of_not_facet
-- name    : NRR.FoxNeuwirth.signedIncidence_of_not_facet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:10:26.817128+00:00
-- url     : https://prove2.me/theorems/52c4b26c-3768-5f5d-b67a-4fd8afa66713
-- title:
--   Fox Neuwirth: signed Incidence of not facet
-- statement:
--   The Fox Neuwirth construction uses the signed Incidence of not facet property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrientedBoundary.lean#L62-L65
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrientedBoundary.lean#L62-L65

import Definitions.hex_1a.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_Orientation
import Definitions.hex_95.hex_b1.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrientedBoundary
set_option autoImplicit true
open NRR
variable {p : Nat}
open NRR.FoxNeuwirth
noncomputable section

theorem NRR.FoxNeuwirth.signedIncidence_of_not_facet
    {a b : BarredPermutation p} (h : ¬ a.IsFacet b) :
    signedIncidence a b = 0 := by sorry
