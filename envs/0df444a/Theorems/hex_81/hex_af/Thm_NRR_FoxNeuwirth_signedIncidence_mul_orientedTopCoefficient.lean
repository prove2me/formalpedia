-- Prove2me | Theorems.hex_81.hex_af.Thm_NRR_FoxNeuwirth_signedIncidence_mul_orientedTopCoefficient
-- name    : NRR.FoxNeuwirth.signedIncidence_mul_orientedTopCoefficient
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:28:24.048545+00:00
-- url     : https://prove2.me/theorems/81af9b6d-7e18-53fb-b097-1df49d2aca18
-- title:
--   Fox Neuwirth: signed Incidence mul oriented Top Coefficient
-- statement:
--   A supported top cell contributes precisely the chosen orientation of its facet.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ModPOrbitCycle.lean#L51-L63
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ModPOrbitCycle.lean#L51-L63

import Mathlib.Data.ZMod.Basic
import Definitions.hex_95.hex_b1.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrientedBoundary
import Definitions.hex_0d.hex_c8.Def_NRR_PrimePolyhedron_FoxNeuwirth_PrimeBoundary
import Definitions.hex_39.hex_39.Def_NRR_PrimePolyhedron_FoxNeuwirth_ModPOrbitCycle
set_option autoImplicit true
open NRR
variable {p : Nat}
open NRR.FoxNeuwirth

theorem NRR.FoxNeuwirth.signedIncidence_mul_orientedTopCoefficient
    (hp : Nat.Prime p)
    {a b : BarredPermutation p}
    (hab : a.IsFacet b) (hb : b.IsTop) :
    (signedIncidence a b : ZMod p) * orientedTopCoefficient b =
      (a.orientationSign : ZMod p) := by sorry
