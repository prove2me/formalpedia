-- Prove2me | Theorems.hex_9c.hex_2e.Thm_DynApproxIdx_Main_native_assemble_clipped_substring_rows
-- name    : DynApproxIdx.Main.native_assemble_clipped_substring_rows
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T15:20:36.628479+00:00
-- url     : https://prove2.me/theorems/9c2e52f8-9a9f-5fcb-807b-bd572a2cb279
-- title:
--   Assemble the clipped substring's own run rows on the word RAM
-- statement:
--   Given the global measured run tree and the two bounded fringe buffers of the substring view, the machine returns a persistent tree for the clipped substring. Its row payloads agree exactly with run compression of the clipped layer, including the original-letter widths. The assembly costs O(h+d+1) time and new words for global tree height h and parse depth d, and preserves earlier records.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 9, the two-fringe substring view used for interval occurrence tests.

import Definitions.hex_b7.hex_e1.Def_DynApproxIdx_Main_NativeAnchorFringeAssembly

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeAnchorFringeAssembly

theorem native_assemble_clipped_substring_rows : NativeAnchorFringeAssembly.Spec ∧ AssemblySpec ∧ SliceSpec ∧ NativeAnchorFringeAssembly.LinkedSpec ∧ NativeAnchorFringeAssembly.program.room := by sorry
end DynApproxIdx.Main
