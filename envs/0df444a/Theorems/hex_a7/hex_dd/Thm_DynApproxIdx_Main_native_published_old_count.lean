-- Prove2me | Theorems.hex_a7.hex_dd.Thm_DynApproxIdx_Main_native_published_old_count
-- name    : DynApproxIdx.Main.native_published_old_count
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-12T22:49:45.16293+00:00
-- url     : https://prove2.me/theorems/a7dd43ef-0c87-52fe-a101-e79597752e55
-- title:
--   Old-side publication bounds dictionary growth
-- statement:
--   When the old patch side is ready and publishes, the updated signature table contains at most the original table count plus the old side's physical patch size.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Derived from native_parse_pack_count_growth and the row-count bound in the old-side publication contract.

import Definitions.hex_1e.hex_4b.Def_DynApproxIdx_Main_NativePublishedOldCount

namespace DynApproxIdx.Main
open OrderedNameTable NumericParsePass NativeExecutePatchPair NativePublishedOldCount

theorem native_published_old_count : NativePublishedOldCount.Spec := by sorry
end DynApproxIdx.Main
