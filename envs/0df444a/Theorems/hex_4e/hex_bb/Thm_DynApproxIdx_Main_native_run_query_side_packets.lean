-- Prove2me | Theorems.hex_4e.hex_bb.Thm_DynApproxIdx_Main_native_run_query_side_packets
-- name    : DynApproxIdx.Main.native_run_query_side_packets
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T23:23:36.563228+00:00
-- url     : https://prove2.me/theorems/4ebbf65e-f52d-5e5e-9de7-1c9ec9c435c3
-- title:
--   Sample query symbols and restore the parser state
-- statement:
--   A native fragment samples the emitted symbols with mixed permanent and temporary side caches, preserves its heap frame, and restores the actual parser registers.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_a4.hex_12.Def_DynApproxIdx_Main_NativeRunQuerySidePackets

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeRunQuerySidePackets

theorem native_run_query_side_packets : NativeRunQuerySidePackets.Spec := by sorry
end DynApproxIdx.Main
