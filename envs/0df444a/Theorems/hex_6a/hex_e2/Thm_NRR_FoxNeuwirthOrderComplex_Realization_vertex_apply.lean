-- Prove2me | Theorems.hex_6a.hex_e2.Thm_NRR_FoxNeuwirthOrderComplex_Realization_vertex_apply
-- name    : NRR.FoxNeuwirthOrderComplex.Realization.vertex_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:23:25.65351+00:00
-- url     : https://prove2.me/theorems/6ae28246-4c0b-5d2b-81a2-890c4d5f35ca
-- title:
--   Realization: vertex apply
-- statement:
--   The Realization construction uses the vertex apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrderComplex.lean#L247-L250
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrderComplex.lean#L247-L250

import Definitions.hex_1a.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_Orientation
import Definitions.hex_5d.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplex
set_option autoImplicit true
open NRR
variable {p d m l : Nat}
open NRR.FoxNeuwirthOrderComplex
noncomputable section
open NRR.FoxNeuwirthOrderComplex.Realization

theorem NRR.FoxNeuwirthOrderComplex.Realization.vertex_apply
    (c d : BarredPermutation p) :
    vertex c d = if d = c then 1 else 0 := by sorry

attribute [defeq] NRR.FoxNeuwirthOrderComplex.Realization.vertex_apply
