-- Prove2me | Theorems.hex_5c.hex_2b.Thm_DynApproxIdx_Main_native_drain_pattern_input
-- name    : DynApproxIdx.Main.native_drain_pattern_input
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T15:33:11.369485+00:00
-- url     : https://prove2.me/theorems/5c2b45cb-f6ff-5302-9983-0eb73affbb08
-- title:
--   The RAM drains a pattern without storing it
-- statement:
--   A fixed word-RAM routine consumes a query pattern from the input tape without copying it into heap memory. Given a pattern whose words fit the RAM and whose length fits the address range, it consumes exactly the pattern, preserves all heap cells outside its control registers, and uses 3 times the pattern length plus two steps.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Word-RAM query input handling for the fixed-scale approximate text index.

import Definitions.hex_fd.hex_41.Def_DynApproxIdx_Main_NativeDrainPatternInput

namespace DynApproxIdx.Main
theorem native_drain_pattern_input : NativeDrainPatternInput.Spec := by sorry
end DynApproxIdx.Main
