-- Prove2me | Theorems.hex_57.hex_b6.Thm_NRR_BarredPermutation_isFacet_relabel_iff
-- name    : NRR.BarredPermutation.isFacet_relabel_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:10:57.177134+00:00
-- url     : https://prove2.me/theorems/57b6a6fb-e102-5d38-a379-036e845af6b0
-- title:
--   Barred Permutation: is Facet relabel iff
-- statement:
--   Relabelling reflects as well as preserves the facet relation.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/Orientation.lean#L120-L150
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/Orientation.lean#L120-L150

import Definitions.hex_c1.hex_9b.Def_NRR_PrimePolyhedron_FoxNeuwirth_BarredPermutation
import Definitions.hex_1a.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_Orientation
set_option autoImplicit true
open NRR
variable {p : Nat}
open NRR.BarredPermutation

theorem NRR.BarredPermutation.isFacet_relabel_iff
    (sigma : Equiv.Perm (Fin p)) (a b : BarredPermutation p) :
    (a.relabel sigma).IsFacet (b.relabel sigma) ↔ a.IsFacet b := by sorry
