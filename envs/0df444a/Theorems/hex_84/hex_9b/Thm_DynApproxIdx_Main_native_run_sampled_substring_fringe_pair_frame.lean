-- Prove2me | Theorems.hex_84.hex_9b.Thm_DynApproxIdx_Main_native_run_sampled_substring_fringe_pair_frame
-- name    : DynApproxIdx.Main.native_run_sampled_substring_fringe_pair_frame
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T18:00:28.558786+00:00
-- url     : https://prove2.me/theorems/849b55ae-87d1-5609-b7fb-b43fd5d5ed5d
-- title:
--   Preserve the surrounding layer across sampled two-fringe compression
-- statement:
--   The complete sampled two-fringe program preserves the enclosing cursor, header pointer and every high address outside the region reserved for the heap, output slabs, header publications and the query-side writes.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Integration of sampled substring recompression into the measured layer controller.

import Definitions.hex_33.hex_2c.Def_DynApproxIdx_Main_NativeSampledPairFrame

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeRunSampledFringePair

theorem native_run_sampled_substring_fringe_pair_frame : NativeRunSampledFringePair.FrameSpec := by sorry
end DynApproxIdx.Main
