-- Prove2me | Theorems.hex_84.hex_0e.Thm_NRR_OrbitRepresentativeData_exists_ne_zero_of_orbitSum_ne_zero
-- name    : NRR.OrbitRepresentativeData.exists_ne_zero_of_orbitSum_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:33:54.650443+00:00
-- url     : https://prove2.me/theorems/840e7577-1135-593d-a410-49528639a81e
-- title:
--   Orbit Representative Data: exists ne zero of orbit Sum ne zero
-- statement:
--   A nonzero orbit sum has a representative with nonzero contribution.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrbitRepresentatives.lean#L43-L52
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrbitRepresentatives.lean#L43-L52

import Definitions.hex_ff.hex_48.Def_NRR_PrimePolyhedron_FoxNeuwirth_CellularCycle
import Definitions.hex_56.hex_a9.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrbitRepresentatives
set_option autoImplicit true
open NRR
open scoped BigOperators
open NRR.OrbitRepresentativeData
variable {G X R : Type*}
  [Group G] [MulAction G X] [Fintype G] [Fintype X]
  [DecidableEq X] [CommRing R]

theorem NRR.OrbitRepresentativeData.exists_ne_zero_of_orbitSum_ne_zero
    (D : OrbitRepresentativeData G X) (f : X → R)
    (h : D.orbitSum f ≠ 0) :
    ∃ x ∈ D.representatives, f x ≠ 0 := by sorry
