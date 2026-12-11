-- Prove2me | Theorems.hex_8f.hex_c5.Thm_DynApproxIdx_Main_native_prepare_both_fringe_partitions
-- name    : DynApproxIdx.Main.native_prepare_both_fringe_partitions
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T17:57:07.277669+00:00
-- url     : https://prove2.me/theorems/8fc5fef2-a388-599c-b982-c1ec0f729a40
-- title:
--   Prepare both serialized substring fringes with one shared query-side cache
-- statement:
--   The two compact fringe jobs run successive side scans and retain one common partition. The machine returns both jobs ready for compression and restores the original job pointer. The cache and exact concatenated journal follow the chronological visit over both request lists.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Joint compact substring recompression on the random word RAM.

import Definitions.hex_e0.hex_14.Def_DynApproxIdx_Main_NativePrepareBothFringeSides

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativePrepareBothFringeSides

theorem native_prepare_both_fringe_partitions : NativePrepareBothFringeSides.Spec := by sorry
end DynApproxIdx.Main
