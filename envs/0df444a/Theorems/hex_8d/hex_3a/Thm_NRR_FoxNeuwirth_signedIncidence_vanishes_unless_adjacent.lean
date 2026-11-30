-- Prove2me | Theorems.hex_8d.hex_3a.Thm_NRR_FoxNeuwirth_signedIncidence_vanishes_unless_adjacent
-- name    : NRR.FoxNeuwirth.signedIncidence_vanishes_unless_adjacent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:21:20.701193+00:00
-- url     : https://prove2.me/theorems/8d3a90b4-5e77-57e0-b9d2-535e860e8531
-- title:
--   Fox Neuwirth: signed Incidence vanishes unless adjacent
-- statement:
--   Incidence can only occur in adjacent dimensions.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrientedBoundary.lean#L76-L82
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrientedBoundary.lean#L76-L82

import Definitions.hex_1a.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_Orientation
import Definitions.hex_95.hex_b1.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrientedBoundary
set_option autoImplicit true
open NRR
variable {p : Nat}
open NRR.FoxNeuwirth
noncomputable section

theorem NRR.FoxNeuwirth.signedIncidence_vanishes_unless_adjacent
    (a b : BarredPermutation p)
    (h : a.dualDimension + 1 ≠ b.dualDimension) :
    signedIncidence a b = 0 := by sorry
