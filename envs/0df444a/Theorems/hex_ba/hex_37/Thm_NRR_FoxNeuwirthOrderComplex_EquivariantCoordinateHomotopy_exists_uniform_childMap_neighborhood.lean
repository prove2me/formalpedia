-- Prove2me | Theorems.hex_ba.hex_37.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantCoordinateHomotopy_exists_uniform_childMap_neighborhood
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantCoordinateHomotopy.exists_uniform_childMap_neighborhood
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:20:56.099015+00:00
-- url     : https://prove2.me/theorems/ba37c128-3854-556c-b7b8-b0a861e9a75d
-- title:
--   Equivariant Coordinate Homotopy: exists uniform child Map neighborhood
-- statement:
--   Nearby parameters give uniformly close frozen child maps.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ChildMapLocalHomotopy.lean#L55-L78
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ChildMapLocalHomotopy.lean#L55-L78

import Definitions.hex_4f.hex_9b.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantCoordinateHomotopy
import Definitions.hex_41.hex_30.Def_NRR_PrimePolyhedron_FoxNeuwirth_NegativeReferenceCoordinateMap
import Mathlib.Topology.UniformSpace.HeineCantor
import Definitions.hex_97.hex_ad.Def_NRR_PrimePolyhedron_FoxNeuwirth_ChildMapLocalHomotopy
set_option autoImplicit true
open NRR
open Geometry
open scoped BigOperators
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantCoordinateHomotopy
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.EquivariantCoordinateHomotopy.exists_uniform_childMap_neighborhood
    {K : Geometry.ConvexBody Plane} {A : Real}
    (hp : Nat.Prime p) (hA : 0 < A)
    (phi : NiceMV (BodySpace K (A / (p : Real))))
    (z : BodySpace K A × SignedInterval)
    {eps : Real} (heps : 0 < eps) :
    ∃ U : Set (BodySpace K A × SignedInterval),
      IsOpen U ∧ z ∈ U ∧
        ∀ w ∈ U, ∀ x : Realization p,
          ‖childMap hp hA phi w x - childMap hp hA phi z x‖ < eps := by sorry
