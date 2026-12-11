-- Prove2me | Theorems.hex_49.hex_83.Thm_DynApproxIdx_Main_native_preserve_exact_measured_query_build_frame
-- name    : DynApproxIdx.Main.native_preserve_exact_measured_query_build_frame
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-11T00:53:30.248652+00:00
-- url     : https://prove2.me/theorems/49833d4d-f7d0-5c2c-9fe9-5f9167dc4332
-- title:
--   Preserve the exact measured query-layer heap frame
-- statement:
--   The measured builder preserves every heap word except its specified source, companion and visit-job writes and saved dictionary field.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_d3.hex_cf.Def_DynApproxIdx_Main_NativeConstructQueryLayerFrame

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeConstructQueryLayerFrame

theorem native_preserve_exact_measured_query_build_frame : NativeConstructQueryLayerFrame.Spec := by sorry
end DynApproxIdx.Main
