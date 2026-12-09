-- Prove2me | Theorems.hex_76.hex_7c.Thm_DynApproxIdx_Main_native_retained_parse_contexts
-- name    : DynApproxIdx.Main.native_retained_parse_contexts
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T21:15:42.362967+00:00
-- url     : https://prove2.me/theorems/767cbfb9-c282-5a1a-9a08-99d6898b653c
-- title:
--   A single native rank descent reads an exact run or pair context using one reusable nine-word block
-- statement:
--   For either shared-recompression pass, a rank descent returns the exact measured prefix or suffix containing the requested number of tokens. The result includes its input length, raw spelling length, number of compressed parents, boundary IDs and side bits, and both endpoint run lengths. Empty selections return a null pointer. The run takes at most 48 instructions per binary tree level plus a constant. It uses one reusable nine-word buffer and preserves the source tree, companion plane and external tapes. All intermediate numerical bounds follow from the number of source tokens, their total raw spelling length and the range of their names.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 3 and 5, local recompression edit propagation on measured sequence trees.

import Definitions.hex_73.hex_7c.Def_DynApproxIdx_Main_NativeContextRead

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeContextRead

theorem native_retained_parse_contexts : NativeContextReadSpec ∧ SemanticContextReadSpec := by sorry
end DynApproxIdx.Main
