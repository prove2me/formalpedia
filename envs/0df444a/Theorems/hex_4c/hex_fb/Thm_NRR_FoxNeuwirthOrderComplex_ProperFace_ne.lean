-- Prove2me | Theorems.hex_4c.hex_fb.Thm_NRR_FoxNeuwirthOrderComplex_ProperFace_ne
-- name    : NRR.FoxNeuwirthOrderComplex.ProperFace.ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:24:08.464584+00:00
-- url     : https://prove2.me/theorems/4cfbf7c0-6a62-5c0d-a05e-35b3e3da4fa9
-- title:
--   Proper Face: ne
-- statement:
--   A proper face is never equal to the cell containing it.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrderComplex.lean#L37-L41
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrderComplex.lean#L37-L41

import Definitions.hex_1a.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_Orientation
import Definitions.hex_5d.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplex
set_option autoImplicit true
open NRR
variable {p d m l : Nat}
open NRR.FoxNeuwirthOrderComplex
noncomputable section

theorem NRR.FoxNeuwirthOrderComplex.ProperFace.ne {a b : BarredPermutation p} (h : ProperFace a b) :
    a ≠ b := by sorry
