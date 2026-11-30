-- Prove2me | Theorems.hex_48.hex_fc.Thm_NRR_FoxNeuwirthOrderComplex_Realization_nonneg
-- name    : NRR.FoxNeuwirthOrderComplex.Realization.nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:23:55.780104+00:00
-- url     : https://prove2.me/theorems/48fcd6b9-f0dc-5028-a761-93c8eaa5e508
-- title:
--   Realization: nonneg
-- statement:
--   Every barycentric coordinate is nonnegative.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrderComplex.lean#L201-L203
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrderComplex.lean#L201-L203

import Definitions.hex_1a.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_Orientation
import Definitions.hex_5d.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplex
set_option autoImplicit true
open NRR
variable {p d m l : Nat}
open NRR.FoxNeuwirthOrderComplex
noncomputable section
open NRR.FoxNeuwirthOrderComplex.Realization

theorem NRR.FoxNeuwirthOrderComplex.Realization.nonneg (x : Realization p) (c : BarredPermutation p) :
    0 ≤ x c := by sorry
