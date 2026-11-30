-- Prove2me | Theorems.hex_b2.hex_cb.Thm_NRR_FoxNeuwirthOrderComplex_Realization_vertex_self
-- name    : NRR.FoxNeuwirthOrderComplex.Realization.vertex_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:23:22.825601+00:00
-- url     : https://prove2.me/theorems/b2cb1966-16bd-50c9-bd62-2bf2f4464fd4
-- title:
--   Realization: vertex self
-- statement:
--   The Realization construction uses the vertex self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrderComplex.lean#L252-L254
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrderComplex.lean#L252-L254

import Definitions.hex_1a.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_Orientation
import Definitions.hex_5d.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplex
set_option autoImplicit true
open NRR
variable {p d m l : Nat}
open NRR.FoxNeuwirthOrderComplex
noncomputable section
open NRR.FoxNeuwirthOrderComplex.Realization

theorem NRR.FoxNeuwirthOrderComplex.Realization.vertex_self (c : BarredPermutation p) :
    vertex c c = 1 := by sorry
