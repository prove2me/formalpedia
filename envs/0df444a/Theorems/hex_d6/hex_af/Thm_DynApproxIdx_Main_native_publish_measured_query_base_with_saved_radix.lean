-- Prove2me | Theorems.hex_d6.hex_af.Thm_DynApproxIdx_Main_native_publish_measured_query_base_with_saved_radix
-- name    : DynApproxIdx.Main.native_publish_measured_query_base_with_saved_radix
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-11T02:33:34.122851+00:00
-- url     : https://prove2.me/theorems/d6afa591-ceb2-5075-a9ad-6a05c5c9fe8e
-- title:
--   Retain the comparison radix across measured query initialization
-- statement:
--   The row-zero publisher retains the exact enlarged comparison radix in its physical caller frame.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_6a.hex_0a.Def_DynApproxIdx_Main_NativePublishMeasuredQueryBaseRadix

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativePublishMeasuredQueryBaseRadix

theorem native_publish_measured_query_base_with_saved_radix : NativePublishMeasuredQueryBaseRadix.Spec := by sorry
end DynApproxIdx.Main
