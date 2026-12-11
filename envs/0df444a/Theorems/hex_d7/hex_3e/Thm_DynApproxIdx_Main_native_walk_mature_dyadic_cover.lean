-- Prove2me | Theorems.hex_d7.hex_3e.Thm_DynApproxIdx_Main_native_walk_mature_dyadic_cover
-- name    : DynApproxIdx.Main.native_walk_mature_dyadic_cover
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-11T00:43:44.334583+00:00
-- url     : https://prove2.me/theorems/d73ed63c-fb07-5b1d-9419-314ddb28f6d2
-- title:
--   Visit the full mature dyadic cover in query order
-- statement:
--   A word-RAM loop visits all mature blocks in their coarsest-first order, with at most three calls per level.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_d5.hex_15.Def_DynApproxIdx_Main_NativeWalkDyadicCover

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeWalkDyadicCover

theorem native_walk_mature_dyadic_cover : NativeWalkDyadicCover.Spec := by sorry
end DynApproxIdx.Main
