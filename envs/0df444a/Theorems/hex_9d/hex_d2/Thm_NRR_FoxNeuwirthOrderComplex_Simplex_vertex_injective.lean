-- Prove2me | Theorems.hex_9d.hex_d2.Thm_NRR_FoxNeuwirthOrderComplex_Simplex_vertex_injective
-- name    : NRR.FoxNeuwirthOrderComplex.Simplex.vertex_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:24:08.078195+00:00
-- url     : https://prove2.me/theorems/9dd24357-e419-5ced-93bb-6082cbacc3f5
-- title:
--   Simplex: vertex injective
-- statement:
--   Vertices in a strict chain are pairwise distinct.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrderComplex.lean#L94-L100
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrderComplex.lean#L94-L100

import Definitions.hex_1a.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_Orientation
import Definitions.hex_5d.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplex
set_option autoImplicit true
open NRR
variable {p d m l : Nat}
open NRR.FoxNeuwirthOrderComplex
noncomputable section
open NRR.FoxNeuwirthOrderComplex.Simplex

theorem NRR.FoxNeuwirthOrderComplex.Simplex.vertex_injective (s : Simplex p d) :
    Function.Injective s := by sorry
