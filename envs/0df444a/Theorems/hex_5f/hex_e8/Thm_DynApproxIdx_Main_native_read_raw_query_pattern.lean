-- Prove2me | Theorems.hex_5f.hex_e8.Thm_DynApproxIdx_Main_native_read_raw_query_pattern
-- name    : DynApproxIdx.Main.native_read_raw_query_pattern
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T22:50:56.29823+00:00
-- url     : https://prove2.me/theorems/5fe8d498-6f5f-5e80-b074-6a842b1f4328
-- title:
--   Read the actual length-bounded raw query pattern
-- statement:
--   The RAM reads the supplied pattern words into their physical array and preserves the remaining operation stream and the surrounding heap.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_d2.hex_25.Def_DynApproxIdx_Main_NativeRawPatternInput

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeRawPatternInput

theorem native_read_raw_query_pattern : NativeRawPatternInput.Spec := by sorry
end DynApproxIdx.Main
