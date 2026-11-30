-- Prove2me | Theorems.hex_76.hex_e0.Thm_NRR_FoxNeuwirth_mem_faces_iff
-- name    : NRR.FoxNeuwirth.mem_faces_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:10:31.417154+00:00
-- url     : https://prove2.me/theorems/76e05180-b6fd-5898-ac1f-b8e391c78709
-- title:
--   Fox Neuwirth: mem faces iff
-- statement:
--   The Fox Neuwirth construction uses the mem faces iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrientedBoundary.lean#L31-L33
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrientedBoundary.lean#L31-L33

import Definitions.hex_1a.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_Orientation
import Definitions.hex_95.hex_b1.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrientedBoundary
set_option autoImplicit true
open NRR
variable {p : Nat}
open NRR.FoxNeuwirth
noncomputable section

theorem NRR.FoxNeuwirth.mem_faces_iff (a b : BarredPermutation p) :
    a ∈ faces b ↔ a.IsFace b := by sorry
