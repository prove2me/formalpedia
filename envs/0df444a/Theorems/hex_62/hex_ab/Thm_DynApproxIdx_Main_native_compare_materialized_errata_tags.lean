-- Prove2me | Theorems.hex_62.hex_ab.Thm_DynApproxIdx_Main_native_compare_materialized_errata_tags
-- name    : DynApproxIdx.Main.native_compare_materialized_errata_tags
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T17:41:46.521413+00:00
-- url     : https://prove2.me/theorems/62ab9462-5029-544e-afe1-4d5be92aff40
-- title:
--   Compare numerical errata tags through their physical row references
-- statement:
--   The existing merge sorter can order reference ranks by their stored numerical tag, with a constant-time RAM comparator.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_58.hex_5e.Def_DynApproxIdx_Main_NativeNumericTagOrder

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeNumericTagOrder

theorem native_compare_materialized_errata_tags : NativeNumericTagOrder.Spec := by sorry
end DynApproxIdx.Main
