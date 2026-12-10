-- Prove2me | Theorems.hex_c6.hex_2a.Thm_DynApproxIdx_Main_native_weighted_substring_run_formation
-- name    : DynApproxIdx.Main.native_weighted_substring_run_formation
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T13:45:41.899081+00:00
-- url     : https://prove2.me/theorems/c62ac109-6046-5d58-b50e-7076b4aef98c
-- title:
--   Construct the exact substring run descriptors in time linear in the number of input blocks
-- statement:
--   The RAM consumes triples of a canonical symbol identifier, its original-letter width, and a positive multiplicity. It emits the six-word descriptors of run compression on the entire expanded sequence, in order, within sixteen steps per input block plus one. It preserves the input and output tapes and memory outside two cursors and the occupied destination records.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Substring fringe recompression on a shared parse, run passes.

import Definitions.hex_86.hex_32.Def_DynApproxIdx_Main_NativeWeightedRunFormation

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeWeightedRunFormation

theorem native_weighted_substring_run_formation : WeightedSpec := by sorry
end DynApproxIdx.Main
