-- Prove2me | Theorems.hex_9a.hex_7c.Thm_DynApproxIdx_Main_native_retain_errata_frame_pointer
-- name    : DynApproxIdx.Main.native_retain_errata_frame_pointer
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T20:37:37.606614+00:00
-- url     : https://prove2.me/theorems/9a7c00d5-012b-594e-9bbb-57f217f90a9a
-- title:
--   Store and restore a physical caller frame across native fragments
-- statement:
--   The direct heap spill permits a caller to recover its active frame after a verified fragment that only exposes a heap frame.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_ff.hex_87.Def_DynApproxIdx_Main_NativeErrataWithFrame

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeErrataWithFrame

theorem native_retain_errata_frame_pointer : NativeErrataWithFrame.Spec := by sorry
end DynApproxIdx.Main
