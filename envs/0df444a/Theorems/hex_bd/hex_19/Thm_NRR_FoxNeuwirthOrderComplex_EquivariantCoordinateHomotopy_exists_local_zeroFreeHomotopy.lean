-- Prove2me | Theorems.hex_bd.hex_19.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantCoordinateHomotopy_exists_local_zeroFreeHomotopy
-- name    : NRR.FoxNeuwirthOrderComplex.EquivariantCoordinateHomotopy.exists_local_zeroFreeHomotopy
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:20:57.066591+00:00
-- url     : https://prove2.me/theorems/bd19433a-ca97-559d-84e3-1180b29c3d96
-- title:
--   Equivariant Coordinate Homotopy: exists local zero Free Homotopy
-- statement:
--   Outside the projected zero set, nearby frozen child maps are joined by a zero-free equivariant
--   straight-line homotopy.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ChildMapLocalHomotopy.lean#L108-L139
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ChildMapLocalHomotopy.lean#L108-L139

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

theorem NRR.FoxNeuwirthOrderComplex.EquivariantCoordinateHomotopy.exists_local_zeroFreeHomotopy
    {K : Geometry.ConvexBody Plane} {A : Real}
    (hp : Nat.Prime p) (hA : 0 < A)
    (phi : NiceMV (BodySpace K (A / (p : Real))))
    (z : BodySpace K A × SignedInterval)
    (hz : z ∈ ((orderComplexModel hp).projectedAllChildrenZeroSet hA phi)ᶜ) :
    ∃ (U : Set (BodySpace K A × SignedInterval))
      (hUout : U ⊆ ((orderComplexModel hp).projectedAllChildrenZeroSet hA phi)ᶜ),
      IsOpen U ∧ z ∈ U ∧
      ∀ (w : BodySpace K A × SignedInterval) (hw : w ∈ U),
        Nonempty (ZeroFreeHomotopy hp
          (childZeroFreeMap hp hA phi z hz)
          (childZeroFreeMap hp hA phi w (hUout hw))) := by sorry
