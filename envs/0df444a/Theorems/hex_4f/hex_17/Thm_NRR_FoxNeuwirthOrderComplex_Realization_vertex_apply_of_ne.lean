-- Prove2me | Theorems.hex_4f.hex_17.Thm_NRR_FoxNeuwirthOrderComplex_Realization_vertex_apply_of_ne
-- name    : NRR.FoxNeuwirthOrderComplex.Realization.vertex_apply_of_ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:23:28.181123+00:00
-- url     : https://prove2.me/theorems/4f172e13-9953-5525-95ab-6b5ed7b3965f
-- title:
--   Realization: vertex apply of ne
-- statement:
--   The Realization construction uses the vertex apply of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrderComplex.lean#L256-L259
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrderComplex.lean#L256-L259

import Definitions.hex_1a.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_Orientation
import Definitions.hex_5d.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplex
set_option autoImplicit true
open NRR
variable {p d m l : Nat}
open NRR.FoxNeuwirthOrderComplex
noncomputable section
open NRR.FoxNeuwirthOrderComplex.Realization

theorem NRR.FoxNeuwirthOrderComplex.Realization.vertex_apply_of_ne
    {c d : BarredPermutation p} (h : d ≠ c) :
    vertex c d = 0 := by sorry
