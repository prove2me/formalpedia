-- Prove2me | Theorems.hex_bd.hex_58.Thm_DynApproxIdx_Main_native_lazy_recompression_side
-- name    : DynApproxIdx.Main.native_lazy_recompression_side
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T22:03:39.951336+00:00
-- url     : https://prove2.me/theorems/bd5841cf-d91c-5cba-bf5d-a67736fa5857
-- title:
--   The native half-round side cache consumes one fair bit exactly when a canonical name is first used
-- statement:
--   In eight machine instructions, a cached side lookup returns the previous bit with no access to the coin tape. A fresh lookup consumes one independent uniform word, extracts its low bit, and stores the bit and its initialized flag in ten instructions. The result updates exactly one cache entry, preserves all caller memory and coin positions except those explicitly named, and its nonzero memory at every prefix is bounded by the initial usage plus the five scratch registers and up to two cache cells. The low bit of each uniform positive-width word is exactly uniform on Bool.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 5 and Appendix B, consistent randomized half-compression partitions for dynamically interned canonical signatures.

import Definitions.hex_33.hex_6c.Def_DynApproxIdx_Main_NativeLazyParseSide

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeLazyParseSide

theorem native_lazy_recompression_side : NativeLazySideSpec ∧ FairWordSideSpec := by sorry
end DynApproxIdx.Main
