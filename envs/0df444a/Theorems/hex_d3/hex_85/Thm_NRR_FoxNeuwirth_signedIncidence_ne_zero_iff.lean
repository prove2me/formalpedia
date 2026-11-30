-- Prove2me | Theorems.hex_d3.hex_85.Thm_NRR_FoxNeuwirth_signedIncidence_ne_zero_iff
-- name    : NRR.FoxNeuwirth.signedIncidence_ne_zero_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:10:58.3195+00:00
-- url     : https://prove2.me/theorems/d385ea03-5848-5f00-83ae-eb5191291c56
-- title:
--   Fox Neuwirth: signed Incidence ne zero iff
-- statement:
--   The signed incidence is nonzero exactly for facets.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrientedBoundary.lean#L68-L73
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrientedBoundary.lean#L68-L73

import Definitions.hex_1a.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_Orientation
import Definitions.hex_95.hex_b1.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrientedBoundary
set_option autoImplicit true
open NRR
variable {p : Nat}
open NRR.FoxNeuwirth
noncomputable section

theorem NRR.FoxNeuwirth.signedIncidence_ne_zero_iff
    (a b : BarredPermutation p) :
    signedIncidence a b ≠ 0 ↔ a.IsFacet b := by sorry
