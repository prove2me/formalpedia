-- Prove2me | Theorems.hex_5d.hex_c8.Thm_NRR_BarredPermutation_orientationSign_ne_zero
-- name    : NRR.BarredPermutation.orientationSign_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:09:51.176067+00:00
-- url     : https://prove2.me/theorems/5dc802c8-ab9e-54c2-909b-74163cd72db5
-- title:
--   Barred Permutation: orientation Sign ne zero
-- statement:
--   The chosen orientation never vanishes.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/Orientation.lean#L51-L55
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/Orientation.lean#L51-L55

import Definitions.hex_c1.hex_9b.Def_NRR_PrimePolyhedron_FoxNeuwirth_BarredPermutation
import Definitions.hex_1a.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_Orientation
set_option autoImplicit true
open NRR
variable {p : Nat}
open NRR.BarredPermutation

theorem NRR.BarredPermutation.orientationSign_ne_zero (c : BarredPermutation p) :
    c.orientationSign ≠ 0 := by sorry
