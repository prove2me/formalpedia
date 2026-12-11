-- Prove2me | Theorems.hex_84.hex_5c.Thm_DynApproxIdx_Main_native_copy_raw_pattern_on_late_rejection
-- name    : DynApproxIdx.Main.native_copy_raw_pattern_on_late_rejection
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-11T02:15:08.585307+00:00
-- url     : https://prove2.me/theorems/845cc194-5118-5777-a7db-98a5d34956e5
-- title:
--   Copy the raw pattern on late rejection while retaining the terminal row
-- statement:
--   The native RAM copies the pattern from its high ingress buffer only if the actual top row still has more than one token.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_76.hex_cf.Def_DynApproxIdx_Main_NativeCopyLateQueryPattern

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeCopyLateQueryPattern

theorem native_copy_raw_pattern_on_late_rejection : NativeCopyLateQueryPattern.Spec := by sorry
end DynApproxIdx.Main
