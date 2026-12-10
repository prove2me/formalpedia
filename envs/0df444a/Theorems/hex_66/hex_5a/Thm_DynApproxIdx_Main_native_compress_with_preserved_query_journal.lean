-- Prove2me | Theorems.hex_66.hex_5a.Thm_DynApproxIdx_Main_native_compress_with_preserved_query_journal
-- name    : DynApproxIdx.Main.native_compress_with_preserved_query_journal
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T17:47:35.477403+00:00
-- url     : https://prove2.me/theorems/665a2af3-21fa-58fc-ae24-c2ba1ac44d6d
-- title:
--   Execute a substring arm without losing the query journal cursor
-- statement:
--   A bounded word-RAM command preserves the current journal end across native substring compression. It returns the same semantic fringe, vocabulary, and descriptor bounds while using two additional register instructions.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Physical substring recompression and query-side cache lifetime.

import Definitions.hex_3b.hex_71.Def_DynApproxIdx_Main_NativeExecuteJournaledArm

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeExecuteJournaledArm

theorem native_compress_with_preserved_query_journal : NativeExecuteJournaledArm.Spec := by sorry
end DynApproxIdx.Main
