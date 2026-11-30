-- Prove2me | Theorems.hex_50.hex_73.Thm_NRR_BarredPermutation_isFace_relabel_iff
-- name    : NRR.BarredPermutation.isFace_relabel_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:13:42.618788+00:00
-- url     : https://prove2.me/theorems/50731b30-d519-5a17-bb0e-396798ee4c31
-- title:
--   Barred Permutation: is Face relabel iff
-- statement:
--   Relabelling reflects as well as preserves the face relation.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/Orientation.lean#L87-L117
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/Orientation.lean#L87-L117

import Definitions.hex_c1.hex_9b.Def_NRR_PrimePolyhedron_FoxNeuwirth_BarredPermutation
import Definitions.hex_1a.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_Orientation
set_option autoImplicit true
open NRR
variable {p : Nat}
open NRR.BarredPermutation

theorem NRR.BarredPermutation.isFace_relabel_iff
    (sigma : Equiv.Perm (Fin p)) (a b : BarredPermutation p) :
    (a.relabel sigma).IsFace (b.relabel sigma) ↔ a.IsFace b := by sorry
