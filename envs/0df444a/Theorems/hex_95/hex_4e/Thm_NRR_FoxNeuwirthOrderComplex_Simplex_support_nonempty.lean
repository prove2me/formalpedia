-- Prove2me | Theorems.hex_95.hex_4e.Thm_NRR_FoxNeuwirthOrderComplex_Simplex_support_nonempty
-- name    : NRR.FoxNeuwirthOrderComplex.Simplex.support_nonempty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:24:24.083099+00:00
-- url     : https://prove2.me/theorems/954e354d-8281-5d57-a874-4ba2868ff32a
-- title:
--   Simplex: support nonempty
-- statement:
--   Every order-complex simplex has nonempty support.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrderComplex.lean#L164-L167
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrderComplex.lean#L164-L167

import Definitions.hex_1a.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_Orientation
import Definitions.hex_5d.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplex
set_option autoImplicit true
open NRR
variable {p d m l : Nat}
open NRR.FoxNeuwirthOrderComplex
noncomputable section
open NRR.FoxNeuwirthOrderComplex.Simplex

theorem NRR.FoxNeuwirthOrderComplex.Simplex.support_nonempty (s : Simplex p d) :
    s.support.Nonempty := by sorry
