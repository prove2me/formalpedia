-- Prove2me | Theorems.hex_95.hex_ef.Thm_DynApproxIdx_Main_native_transport_measured_tree_result
-- name    : DynApproxIdx.Main.native_transport_measured_tree_result
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-11T01:15:08.955236+00:00
-- url     : https://prove2.me/theorems/95efd084-2ffd-5940-a99f-9fc8654b7ad7
-- title:
--   Keep the full measured result across disjoint heap writes
-- statement:
--   The exact tree, companion state, and physical lookup survive any write outside their bounded source and companion bands.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_04.hex_e1.Def_DynApproxIdx_Main_NativeTransportMeasuredResult

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeTransportMeasuredResult

theorem native_transport_measured_tree_result : NativeTransportMeasuredResult.Spec := by sorry
end DynApproxIdx.Main
