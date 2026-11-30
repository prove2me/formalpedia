-- Prove2me | Theorems.hex_b4.hex_3d.Thm_NRR_BarredPermutation_orientationTransport_sq
-- name    : NRR.BarredPermutation.orientationTransport_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:09:57.612283+00:00
-- url     : https://prove2.me/theorems/b43dc0c4-0405-5ac8-a03a-3477ba430165
-- title:
--   Barred Permutation: orientation Transport sq
-- statement:
--   Orientation transport is itself a sign.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/Orientation.lean#L63-L72
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/Orientation.lean#L63-L72

import Definitions.hex_c1.hex_9b.Def_NRR_PrimePolyhedron_FoxNeuwirth_BarredPermutation
import Definitions.hex_1a.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_Orientation
set_option autoImplicit true
open NRR
variable {p : Nat}
open NRR.BarredPermutation

theorem NRR.BarredPermutation.orientationTransport_sq
    (sigma : Equiv.Perm (Fin p)) (c : BarredPermutation p) :
    c.orientationTransport sigma * c.orientationTransport sigma = 1 := by sorry
