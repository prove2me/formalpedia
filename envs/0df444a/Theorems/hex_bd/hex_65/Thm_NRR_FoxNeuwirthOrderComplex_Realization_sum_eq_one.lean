-- Prove2me | Theorems.hex_bd.hex_65.Thm_NRR_FoxNeuwirthOrderComplex_Realization_sum_eq_one
-- name    : NRR.FoxNeuwirthOrderComplex.Realization.sum_eq_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:23:53.535992+00:00
-- url     : https://prove2.me/theorems/bd65c079-7fa9-5dd7-abe8-c8bcad63ffae
-- title:
--   Realization: sum eq one
-- statement:
--   Barycentric coordinates sum to one.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrderComplex.lean#L206-L208
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrderComplex.lean#L206-L208

import Definitions.hex_1a.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_Orientation
import Definitions.hex_5d.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplex
set_option autoImplicit true
open NRR
variable {p d m l : Nat}
open NRR.FoxNeuwirthOrderComplex
noncomputable section
open NRR.FoxNeuwirthOrderComplex.Realization

theorem NRR.FoxNeuwirthOrderComplex.Realization.sum_eq_one (x : Realization p) :
    ∑ c, x c = 1 := by sorry
